import P.TranscendenceValuations.CurveOrbitPoints.ScalarColumnImage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.submoduleBinaryPolynomial
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open ProjectiveDynamics.W (aevalEquivEqMinpoly mapBindMvPolynomialEq subalgebraCondition_2 evalIdentity_51 aevalIdentity_51 toAffinePoint algebraMapIdentity_11)
noncomputable section
def IdealValuationSubringCondition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] m (ι : Fin 3 → addSubmonoidInProof K 1) q, PrImpl m ι q → ∃ (A B : addSubmonoidInProof K 2) (n : ℕ),
  A.IsHomogeneous n ∧ B.IsHomogeneous n ∧ ¬ q ∣ A ∧ X 0 * bind₁ ι A = X 1 * bind₁ ι B
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : EncPrimrecCondition κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → addSubmonoidInProof K 1} {q q' : addSubmonoidInProof K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem inj (I : IdealValuationSubringCondition) (B : SpanAdjoinCondition) (p : PrImpl m ι q) : ∃ Δ : addSubmonoidInProof K 1, Δ ≠ 0 ∧ ∀ t t' : Fin 2 → W, aeval t Δ ≠ 0 →
    mvPolynomialEqAeval ι t' = mvPolynomialEqAeval ι t → t' 0 * t 1 = t' 1 * t 0 := by
  obtain ⟨A, A', n, a, -, d, e⟩ := I K m ι q p
  refine ⟨_, mt ((B K m ι q p).1 A (SubfieldWittVectorCondition.totalDegreeEqM a fun z => d (z ▸ dvd_zero q)).1).1 d, fun t t' h h' => ?_⟩
  have k : ∀ s : Fin 2 → W, s 0 * aeval (mvPolynomialEqAeval ι s) A = s 1 * aeval (mvPolynomialEqAeval ι s) A' := fun s : Fin (1 + 1) → W => by
    have := congrArg (aeval s) e
    rw [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
    exact this
  have := k t'
  rw [h'] at this
  exact mul_right_cancel₀ (b := aeval (mvPolynomialEqAeval ι t) A) (fun z => h ((aeval_bind₁ _ _ _).trans z))
    (by linear_combination t 1 * this - t' 1 * k t)
theorem ev (h : g.eNNRealIdentity ι = fun i => bind₁ (fun k => X k ^ e) (ι' i)) (s : Fin 2 → W) : g.eNNRealIdentity (mvPolynomialEqAeval ι s) = mvPolynomialEqAeval ι' (s ^ e) :=
  (rootCompAevalApplyEq g ((aeval s : addSubmonoidInProof K 1 →ₐ[K] W).restrictScalars κ) ι).trans (_root_.funext fun i =>
    (congrArg (aeval s : addSubmonoidInProof K 1 →ₐ[K] W) (congrFun h i)).trans ((aeval_bind₁ s _ _).trans
      (congrArg (fun y : Fin 2 → W => aeval y (ι' i)) (_root_.funext fun k =>
        (map_pow _ _ _).trans (congrArg (· ^ e) (aeval_X _ _))))))
theorem pNeNatDegree (e0 : 0 < e) (s : Fin 2 → W) : ∃ r, r ^ e = s :=
  ⟨_, funext fun i => (IsAlgClosed.exists_pow_nat_eq (s i) e0).choose_spec⟩
theorem on (p : PrImpl m ι q) (s : Fin 2 → W) : eval (mvPolynomialEqAeval ι s) (map (algebraMap K W) q) = 0 :=
  (eval_map _ _ _).trans ((aeval_bind₁ s ι q).symm.trans (by rw [p.on, map_zero]))
theorem algebraMapIdentity_96 (ι : Fin 3 → addSubmonoidInProof K 1) (s : Fin 2 → W) : mvPolynomialEqAeval (fun i => map (algebraMap K W) (ι i)) s = mvPolynomialEqAeval ι s :=
  funext fun _ => aeval_map_algebraMap W s _
theorem coneImpl (p : PrImpl m ι q) {S : Set (Fin 2 → W)} (h : ∀ c : W, ∀ s ∈ S, c • s ∈ S) (c : W) : ∀ y ∈ mvPolynomialEqAeval ι '' S, c • y ∈ mvPolynomialEqAeval ι '' S := by
  rintro _ ⟨s, a, rfl⟩
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (valuePos_22 p)
  exact ⟨_, h c s a, depIdentityEq p.hom.1 c s⟩
theorem natDegreeIdentity (p : PrImpl m ι q) : SubfieldWittVectorCondition q ∧ q.totalDegree = m := SubfieldWittVectorCondition.totalDegreeEqM p.hom.2 p.prime.ne_zero
theorem mulSingleDistinct (d2 : 2 ≤ f.d) (w : submoduleInProof_12 f b ι) (l : ℕ) (e0 : 0 < e) {J : (Fin 2 → W) → Fin 3 → W}
    (h : ∀ s, (f.pow l).eNNRealIdentity (mvPolynomialEqAeval ι s) = J (s ^ e)) :
    ∃ (n : ℕ) (ζ : W), ζ ≠ 1 ∧ ∀ i s, (f.pow n).eNNRealIdentity (J (Pi.mulSingle i ζ * s)) = (f.pow n).eNNRealIdentity (J s) := by
  obtain ⟨_, ι', _, E, -, -, a, k⟩ := w (l + e * b)
  have lt : e < E := Nat.lt_of_mul_lt_mul_right (((Nat.lt_pow_self d2).trans_le
    (Nat.pow_le_pow_right f.d_pos (Nat.le_add_left _ l))).trans_le a)
  haveI : NeZero (E : W) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot W E
  refine ⟨e * b, η ^ e, hη.pow_ne_one_of_pos_of_lt e0.ne' lt, fun i s => ?_⟩
  obtain ⟨r, rfl⟩ := pNeNatDegree e0 s
  rw [Pi.mulSingle_pow, ← mul_pow, ← h, ← h, ← EncPrimrecCondition.pullDPosIdentity, ← EncPrimrecCondition.pullDPosIdentity, ← EncPrimrecCondition.addEqPullDPos, ev k, ev k, mul_pow,
    ← Pi.mulSingle_pow, hη.pow_eq_one, Pi.mulSingle_one, one_mul]
theorem mono (I : IdealValuationSubringCondition) (B : SpanAdjoinCondition) (w : submoduleInProof_12 f b ι) (ht : AlgebraicIndependent K t) {M : Matrix (Fin 2) (Fin 2) W}
    (M0 : M.det ≠ 0) {z : Fin 2 → W} (z0 : z 0 ≠ z 1) (n : ℕ)
    (h : ∀ s, (f.pow n).eNNRealIdentity (mvPolynomialEqAeval ι (M *ᵥ (z * s))) = (f.pow n).eNNRealIdentity (mvPolynomialEqAeval ι (M *ᵥ s))) :
    ∃ (π : Equiv.Perm (Fin 2)) (μ : Fin 2 → W), ∀ s i, (M *ᵥ s) i = μ i * s (π i) := by
  obtain ⟨_, ι', _, E, -, p, a, k⟩ := w n
  have subalgebraInProof_4 : 0 < E := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos n).trans_le a)
  obtain ⟨Δ, hAevalGt, hΔ⟩ := inj (W := W) I B p
  obtain ⟨N, hN⟩ : ∃ N, N * M = M * diagonal z := ⟨_, nonsing_inv_mul_cancel_right M _ M0.isUnit⟩
  have u : ∀ r : Fin 2 → W, eval r (aeval (fun k => (X k ^ E : addSubmonoidInProof W 1)) Δ) = aeval (r ^ E) Δ := fun r =>
    (comp_aeval_apply _ ((aeval r).restrictScalars K) Δ).trans (congrArg (aeval · Δ) (funext fun i => by simp))
  have v : ∀ r : Fin 2 → W, eval r (N.toMvPolynomial 0 ^ E * X 1 ^ E - N.toMvPolynomial 1 ^ E * X 0 ^ E)
      = (N *ᵥ r) 0 ^ E * r 1 ^ E - (N *ᵥ r) 1 ^ E * r 0 ^ E := fun r => by
    simp only [map_sub, map_mul, map_pow, eval_X, toMvPolynomial_eval_eq_apply]
  obtain ⟨r, rfl⟩ := pNeNatDegree subalgebraInProof_4 t
  rw [(mul_eq_zero.1 (MvPolynomial.funext (p := aeval (fun k => (X k ^ E : addSubmonoidInProof W 1)) Δ *
    (N.toMvPolynomial 0 ^ E * X 1 ^ E - N.toMvPolynomial 1 ^ E * X 0 ^ E)) (q := 0) fun r => by
      obtain ⟨s, rfl⟩ := (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 M0.isUnit)) r
      rw [map_mul, map_zero, u, v, mul_eq_zero, or_iff_not_imp_left]
      exact fun c => sub_eq_zero.2 (hΔ _ ((N *ᵥ M *ᵥ s) ^ E) c (by
        rw [← ev k, ← ev k, ← h, mulVec_mulVec, hN, ← mulVec_mulVec]
        exact congrArg (fun y => (f.pow n).eNNRealIdentity (mvPolynomialEqAeval ι (M *ᵥ y))) (funext (mulVec_diagonal z s)))))).resolve_left
    fun c => hAevalGt (ht.eq_zero_of_aeval_eq_zero _ ((u r).symm.trans (by rw [c, map_zero])))] at v
  have n0 : N 0 1 = 0 := by simpa [mulVec, dotProduct, subalgebraInProof_4.ne'] using (v ![0, 1]).symm
  have n1 : N 1 0 = 0 := by simpa [mulVec, dotProduct, subalgebraInProof_4.ne'] using (v ![1, 0]).symm
  have c : ∀ i j, N i 0 * M 0 j + N i 1 * M 1 j = M i j * z j := fun i j => by
    rw [← mul_diagonal, ← hN, mul_apply, Fin.sum_univ_two]
  have a0 : M 0 0 * M 0 1 = 0 := (mul_eq_zero.1 (by
    linear_combination M 0 0 * c 0 1 - M 0 1 * c 0 0 + (M 0 1 * M 1 0 - M 0 0 * M 1 1) * n0)).resolve_right (sub_ne_zero.2 z0)
  have a1 : M 1 0 * M 1 1 = 0 := (mul_eq_zero.1 (by
    linear_combination M 1 0 * c 1 1 - M 1 1 * c 1 0 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * n1)).resolve_right (sub_ne_zero.2 z0)
  rw [det_fin_two] at M0
  rcases mul_eq_zero.1 a0 with a0 | a0 <;> rcases mul_eq_zero.1 a1 with a1 | a1
  · simp [a0, a1] at M0
  · exact ⟨Equiv.swap 0 1, ![M 0 1, M 1 0], fun s => Fin.forall_fin_two.2 (by simp [mulVec, dotProduct, a0, a1])⟩
  · exact ⟨1, ![M 0 0, M 1 1], fun s => Fin.forall_fin_two.2 (by simp [mulVec, dotProduct, a0, a1])⟩
  · simp [a0, a1] at M0

end
end ProjectiveDynamics.submoduleBinaryPolynomial
