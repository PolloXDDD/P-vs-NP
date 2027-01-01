import PvsNP.ResolutionWholeRewrites

/-! Compose a finite sequence of independently justified circuit
rewrites within one ambient database. Each edge carries an actual
numbered proof and a resource bound; embedding preserves the proof
length and existing rows. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

def EqProof (db : Formula) (u v L : Nat) : Prop :=
  ∃ ss out,run db ss=some out ∧ ss.length≤L ∧ WireEq out u v

theorem eq_proof_refl (db : Formula) (u : Nat) : EqProof db u u 0 :=
  ⟨[],db,rfl,by simp,eq_refl db u⟩

theorem eq_proof_weaken {db : Formula} {u v L K : Nat} (p : EqProof db u v L) (le : L≤K) :
    EqProof db u v K := by
  obtain ⟨ss,out,ok,len,eq⟩ := p
  exact ⟨ss,out,ok,Nat.le_trans len le,eq⟩

/-- Replaying an existing local equality proof in a larger premise
database does not increase the number of proof instructions. -/
theorem eq_proof_embed {db ext : Formula} {u v L : Nat} (p : EqProof db u v L)
    (inc : ∀ c∈db,c∈ext) : EqProof ext u v L := by
  obtain ⟨ss,out,ok,len,eq⟩ := p
  obtain ⟨ts,new,_,proof,exactLen,sub⟩ := embed_run_exact inc ok
  exact ⟨ts,new,proof,by rwa [exactLen],eq.extend sub⟩

def transCost : Nat := 2*localSteps 4 3

theorem eq_proof_trans {db : Formula} {u v w L K : Nat}
    (p : EqProof db u v L) (q : EqProof db v w K) :
    EqProof db u w (L+K+transCost) := by
  obtain ⟨ps,next,ok,len,eq⟩ := p
  obtain ⟨qs,mid,rest,cost,eq2⟩ := eq_proof_embed q (run_subset ok)
  have eq1 := eq.extend (run_subset rest)
  obtain ⟨ts,out,final,bound,eq3⟩ := compose_trans eq1 eq2
  refine ⟨ps++qs++ts,out,?_,?_,eq3⟩
  · rw [run_append,run_append,ok]
    simp [rest,final]
  · simp only [List.length_append]
    change ts.length≤transCost at bound
    omega

def pathEnd (u : Nat) : List Nat → Nat
  | [] => u
  | v::vs => pathEnd v vs

def EqPath (db : Formula) (K : Nat) (u : Nat) : List Nat → Prop
  | [] => True
  | v::vs => EqProof db u v K ∧ EqPath db K v vs

/-- For any number of already specified rewrite edges, the
global proof length is at most (edge bound + transitivity bound)
times the number of edges. Nothing is assumed about the truth of
a rewrite edge without its genuine proof. -/
theorem eq_path_compose {db : Formula} {K u : Nat} {vs : List Nat}
    (path : EqPath db K u vs) : EqProof db u (pathEnd u vs) ((K+transCost)*vs.length) := by
  induction vs generalizing u with
  | nil => simpa [pathEnd] using eq_proof_refl db u
  | cons v vs ih =>
    have q := ih path.2
    have h := eq_proof_trans path.1 q
    apply eq_proof_weaken h
    rw [List.length_cons,Nat.mul_succ]
    omega

end PvsNP.CNF.ResolutionProof
