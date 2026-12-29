import PvsNP.Prefix

/-! Una diagonal fuera de P y la diferencia entre una familia de lenguajes
    y un lenguaje uniforme. No hay hipótesis de pertenencia de la diagonal a NP. -/

set_option autoImplicit false
namespace PvsNP.Diagonal

/-- Una palabra distinta por nivel y por posición de la tabla. -/
def tag (r i : Nat) : Bits := List.replicate r false ++ true :: List.replicate i false

def parse : Bits → Nat × Nat
  | [] => (0, 0)
  | true :: xs => (0, xs.length)
  | false :: xs => ((parse xs).1 + 1, (parse xs).2)

theorem parse_tag (r i : Nat) : parse (tag r i) = (r, i) := by
  induction r with
  | zero => simp [tag, parse]
  | succ r ih =>
    have h : tag (r+1) i = false :: tag r i := by simp [tag, List.replicate_succ]
    rw [h, parse, ih]

/-- El tiempo es polinómico para cada r fijo, pero r forma parte de la entrada. -/
def answer (x : Bits) : Bool :=
  let (r, i) := parse x
  match (Control.pool r)[i]? with
  | none => false
  | some m => !(m.eval x [] ((budget r).atSize x.length) == some true)

def language : Language := fun x => answer x = true

def tests (r : Nat) : List Bits :=
  (List.range (Control.pool r).length).map (tag r)

theorem refute {r i : Nat} {m : Machine} (h : (Control.pool r)[i]? = some m) :
    ¬ CorrectAt m (budget r) language (tag r i) := by
  rintro ⟨b, hb, ok⟩
  cases b <;> simp [language, answer, parse_tag, h, hb] at ok

theorem fails (r : Nat) : Misses language r (budget r) (tests r) := by
  intro m hs
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp ((Control.mem_pool r m).mpr hs)
  exact ⟨tag r i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
    refute (List.getElem?_eq_some_iff.mpr ⟨hi, h⟩)⟩

theorem outside_p : ¬ InP language := by
  intro h
  obtain ⟨r, restricted⟩ := (inP_iff_restricted language).mp h
  exact (not_restricted_iff_misses _ _ _).mpr
    ⟨tests r, by simp [tests], fails r⟩ restricted

/-- La diagonal admite aproximaciones lineales para toda ventana finita,
    aunque ninguna máquina polinómica cubre todas las ventanas. -/
theorem no_unbounded_compactness :
    (∀ n, ∃ m : Machine, Fits m linear language n) ∧ ¬ InP language := by
  refine ⟨fun n => ?_, outside_p⟩
  obtain ⟨m, _, _, fit⟩ := Prefix.interpolation language n
  exact ⟨m, fit⟩

/-- Si se deja elegir el lenguaje *después* del nivel r, incluso P
    proporciona un contraejemplo a todas las máquinas de ese nivel. -/
theorem swapped_quantifiers (r : Nat) :
    ∃ L : Language, InP L ∧ InNP L ∧ Misses L r (budget r) (tests r) := by
  let n := maxLength (tests r)
  have hp := Prefix.truncate_in_p language n
  refine ⟨_, hp, p_subset_np hp, ?_⟩
  intro m hs
  obtain ⟨x, hx, bad⟩ := fails r m hs
  refine ⟨x, hx, fun good => ?_⟩
  obtain ⟨b, hb, ok⟩ := good
  have fit : x.length ≤ n := length_le_maxLength hx
  exact bad ⟨b, hb, by simpa [Prefix.truncate, fit] using ok⟩

end PvsNP.Diagonal
