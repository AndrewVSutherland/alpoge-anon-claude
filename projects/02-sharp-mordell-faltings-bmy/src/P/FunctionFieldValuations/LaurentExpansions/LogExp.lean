import P.FunctionFieldValuations.LaurentExpansions.GenSubring

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace LeExpOfLogLeIntegerTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem mapAddMapMulGt {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : IsThetaGenEvalIdentityActionData u c q w) : IsThetaGenEvalIdentityActionData (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem sumMemAeval {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (genMembership (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebraMapMemGen trivial) (Subring.pow_mem _ (genMembership (by simp)) _)

theorem systemEqDomain [IsAlgClosed K] [submoduleInProof_4 K L] {x : valuationSubringInProof K L} {u z : L} (hu : x.valuationIdentity u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      IsThetaGenEvalIdentityActionData u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at hu
  have matrixInProof_113 : x.1 u = exp (-1) := by rw [x.subtypeIdentity u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.valuationIdentityPos u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := aevalIdentity_131 (transcendentalInProof_7 x hu) (isSeparableInProof x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (OneMemPowFinParamTheory.matrixCard (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (genBound.2 ⟨fun a _ => algebraMapLeOne x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (comapSubmodule_5 x y) < 1 := x.specMapIdentity hy
    change x.1 (comapSubmodule_5 x y / u) ≤ 1
    rcases eq_or_ne (comapSubmodule_5 x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.valuationIdentityPos e0).2 e
      rw [map_div₀, matrixInProof_113, x.subtypeIdentity e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, sumMemAeval c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact sumMemAeval c

end LeExpOfLogLeIntegerTheory

theorem logExp_7 (h : SystemValuationSubringData) : LaurentExpansions.IsOpenValuationConditionCondition := by
  intro K L _ _ _ _ _ _ x u J hJImpl z
  obtain ⟨e1, e2⟩ := h.valuationSubringInProof_20 K L x u
  have hu := e1.2 ⟨J, hJImpl⟩
  have e := e2 J hJImpl
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := LeExpOfLogLeIntegerTheory.systemEqDomain hu hz
  have c' := LeExpOfLogLeIntegerTheory.mapAddMapMulGt J c
  rw [hJImpl.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.valuationSubringInProof_46 K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with analyticAtInProof | analyticAtInProof
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [analyticAtInProof, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ analyticAtInProof

end Arithmetic.FunctionFieldValuations.LaurentExpansions
