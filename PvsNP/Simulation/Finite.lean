import PvsNP.FiniteControl

/-!
Finite data used by the simulations. A list may repeat a value. Its length
is a valid number of control states, since only one code per value is needed.
-/
set_option autoImplicit false
namespace PvsNP.Simulation

class Listed (α : Type) : Prop where
  exists_list : ∃ xs : List α, ∀ x, x ∈ xs

namespace Listed

variable {α β : Type}

noncomputable def all (α : Type) [Listed α] : List α :=
  Classical.choose (Listed.exists_list (α := α))

theorem covers [Listed α] (x : α) : x ∈ all α :=
  Classical.choose_spec (Listed.exists_list (α := α)) x

noncomputable def number [Listed α] (x : α) : Fin (all α).length :=
  Classical.choose (List.mem_iff_get.mp (covers x))

@[simp] theorem get_number [Listed α] (x : α) : (all α).get (number x) = x :=
  Classical.choose_spec (List.mem_iff_get.mp (covers x))

theorem of_map [Listed α] (f : α → β) (onto : ∀ y, ∃ x, f x = y) : Listed β := by
  refine ⟨(all α).map f, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := onto y
  exact List.mem_map.mpr ⟨x,covers x,rfl⟩

instance : Listed Unit := ⟨[()], by simp⟩
instance : Listed Empty := ⟨[], fun e => nomatch e⟩
instance : Listed Bool := ⟨[false,true], by intro b; cases b <;> simp⟩
instance : Listed Move := ⟨Control.moves, Control.mem_moves⟩
instance {n : Nat} : Listed (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

instance [Listed α] : Listed (Option α) := by
  refine ⟨none :: (all α).map some, ?_⟩
  rintro (_ | x)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, covers x, rfl⟩)

instance [Listed α] [Listed β] : Listed (α × β) := by
  refine ⟨(all α).flatMap fun a => (all β).map (Prod.mk a), ?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a, covers a, List.mem_map.mpr ⟨b,covers b,rfl⟩⟩

instance [Listed α] [Listed β] : Listed (α ⊕ β) := by
  refine ⟨(all α).map Sum.inl ++ (all β).map Sum.inr, ?_⟩
  rintro (a | b)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, covers a,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, covers b,rfl⟩)

instance [Listed α] [Listed β] : Listed (α → β) := by
  classical
  by_cases h : Nonempty (α → β)
  · obtain ⟨f⟩ := h
    by_cases ha : Nonempty α
    · obtain ⟨a⟩ := ha
      exact ⟨Control.tables (all β) (f a) (all α), Control.mem_tables _ covers covers⟩
    · exact ⟨[f], fun g => List.mem_singleton.mpr (funext fun x => (ha ⟨x⟩).elim)⟩
  · exact ⟨[],fun f => (h ⟨f⟩).elim⟩

end Listed
end PvsNP.Simulation
