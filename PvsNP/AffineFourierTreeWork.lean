import PvsNP.AffineFourierPairChain

/-! The bound on retained states also bounds every raw internal
product and merge comparison count. Sum these explicit charges
over the recorded nodes. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def ClauseTree.nodes : ClauseTree → Nat
  | .empty => 1
  | .leaf _ => 1
  | .node l r => 1+l.nodes+r.nodes

theorem measure_nodes (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    (measureTree n outside t).records.length=t.nodes := by
  induction t generalizing outside with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir =>
    change ((measureTree n (outside++r.flatten) l).records++
      (measureTree n (outside++l.flatten) r).records).length+1=_
    rw [List.length_append,il,ir]
    simp [ClauseTree.nodes]
    omega

theorem root_record (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    ∃ x∈(measureTree n outside t).records,x.state=(measureTree n outside t).state := by
  cases t with
  | empty => exact ⟨_,List.mem_cons_self,rfl⟩
  | leaf c => exact ⟨_,List.mem_cons_self,rfl⟩
  | node l r => exact ⟨_,List.mem_cons_self,rfl⟩

theorem measured_work {n B : Nat} {t : ClauseTree} {outside : FormCNF}
    (h : ∀ x∈(measureTree n outside t).records,x.state.length≤B)
    {x : NodeRecord} (hx : x∈(measureTree n outside t).records) :
    x.rawProducts≤B^2 ∧ x.keyChecks≤(B^2)^2 := by
  induction t generalizing outside x with
  | empty =>
    have e : x=⟨[],outside,(ClauseTree.empty).contract n outside,0,0⟩ := by simpa [measureTree] using hx
    subst x
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | leaf c =>
    have e : x=⟨[c],outside,(ClauseTree.leaf c).contract n outside,0,0⟩ := by simpa [measureTree] using hx
    subst x
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | node l r il ir =>
    let a := measureTree n (outside++r.flatten) l
    let b := measureTree n (outside++l.flatten) r
    have ha : ∀ y∈a.records,y.state.length≤B := fun y hy => h y
      (List.mem_cons.mpr (.inr (List.mem_append_left _ hy)))
    have hb : ∀ y∈b.records,y.state.length≤B := fun y hy => h y
      (List.mem_cons.mpr (.inr (List.mem_append_right _ hy)))
    obtain ⟨u,hu,eu⟩ := root_record n l (outside++r.flatten)
    obtain ⟨v,hv,ev⟩ := root_record n r (outside++l.flatten)
    have ua := ha u hu
    have vb := hb v hv
    rw [eu] at ua
    rw [ev] at vb
    have raw : (rawMul a.state b.state).length≤B^2 := by
      rw [raw_mul_length,Nat.pow_succ,Nat.pow_one]
      exact Nat.mul_le_mul ua vb
    unfold measureTree at hx
    rcases List.mem_cons.mp hx with e | hm
    · have ep := congrArg NodeRecord.rawProducts e
      have ek := congrArg NodeRecord.keyChecks e
      change x.rawProducts=(rawMul a.state b.state).length at ep
      change x.keyChecks=mergeChecks (rawMul a.state b.state) at ek
      rw [ep,ek]
      exact ⟨raw,Nat.le_trans (merge_checks_bound _) (Nat.pow_le_pow_left raw 2)⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact il ha hm
      · exact ir hb hm

theorem sum_bound {α : Type} {xs : List α} {f : α → Nat} {B : Nat}
    (h : ∀ x∈xs,f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem pair_chain_nodes (ss : List Bits) : (pairChain ss).nodes=4*ss.length+1 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change 1+3+(pairChain ss).nodes=4*(ss.length+1)+1
    omega

theorem pair_chain_total_work (n : Nat) :
    let records := (measureTree n [] (pairChain (unitSeeds n))).records
    (records.map NodeRecord.rawProducts).sum≤4*(4*n+1) ∧
      (records.map NodeRecord.keyChecks).sum≤16*(4*n+1) := by
  let t := pairChain (unitSeeds n)
  let xs := (measureTree n [] t).records
  have h1 : ∀ x∈xs,x.rawProducts≤4 := fun x hx =>
    (measured_work (B:=2) (fun _ hm => pair_chain_peak_two n hm) hx).1
  have h2 : ∀ x∈xs,x.keyChecks≤16 := fun x hx =>
    (measured_work (B:=2) (fun _ hm => pair_chain_peak_two n hm) hx).2
  have len : xs.length=4*n+1 := by
    unfold xs t
    rw [measure_nodes,pair_chain_nodes,unit_seeds_length]
  have a := sum_bound h1
  have b := sum_bound h2
  rw [len,Nat.mul_comm _ 4] at a
  rw [len,Nat.mul_comm _ 16] at b
  exact ⟨a,b⟩

end PvsNP.CNF.Affine.Fourier
