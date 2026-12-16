import P.TranscendenceValuations.CurveOrbitPoints.StatementEqProofType
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CharZeroSubmoduleCondition
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct ProjectiveDynamics.W
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero colLeSpan)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 Lift MvPolynomialAevalCondition IsAlgClosedCharZeroCondition_4 PolynomialDifferentiableCondition)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure AddSubmonoidAppPderivCMulData (G : EncPrimrecCondition κ 2) (m : ℕ) (ι : Fin 3 → addSubmonoidInProof Ω 1) (q : addSubmonoidInProof Ω 2) (m' : ℕ) (ι' : Fin 3 → addSubmonoidInProof Ω 1) (q' : addSubmonoidInProof Ω 2)
    (Φ : EncPrimrecCondition Ω 1) : Prop where
  pr : PrImpl m ι q
  pderivCMul : PrImpl m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, mvPolynomialEqAeval ι' (Φ.eNNRealIdentity t) = c • G.eNNRealIdentity (mvPolynomialEqAeval ι t)

section
variable {G : EncPrimrecCondition κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → addSubmonoidInProof Ω 1} {q q' q₂ q₂' r : addSubmonoidInProof Ω 2} {Φ Φ₂ : EncPrimrecCondition Ω 1}

theorem AddSubmonoidAppPderivCMulData.on (h : AddSubmonoidAppPderivCMulData G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.eNNRealIdentity (mvPolynomialEqAeval ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := CharZeroSubmoduleCondition.on h.pderivCMul dvd_rfl (Φ.eNNRealIdentity t)
  rw [e] at this
  exact (mul_eq_zero.1 ((mvPolynomialIdentity_14 h.pderivCMul.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem AddSubmonoidAppPderivCMulData.asIdealEqP (h : AddSubmonoidAppPderivCMulData G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.pderivCMul.ex
  refine (Φ.pullIsHomogeneous (h.pderivCMul.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.injectivePull).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [evalIdentity_57, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((aevalIdentity_82 t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem AddSubmonoidAppPderivCMulData.evalDistinct (h : AddSubmonoidAppPderivCMulData G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.eNNRealIdentity (mvPolynomialEqAeval ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.pderivCMul.mulIdentity_10 hr).1 ((map_eq_zero_iff _ Φ.injectivePull).1 (MvPolynomial.funext fun t => ?_))
  rw [evalIdentity_57, map_zero]
  exact (aevalIdentity_82 _ r).trans (by rw [e, mvPolynomialIdentity_14 hr]; exact mul_eq_zero_of_right _ (z t))

theorem aevalIdentity_5 [CharZero Ω] (aevalDistinct_2 : SpanAdjoinCondition) (h₁ : AddSubmonoidAppPderivCMulData G m ι q m' ι' q' Φ) (h₂ : AddSubmonoidAppPderivCMulData G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, mvPolynomialEqAeval ι₂ t = mvPolynomialEqAeval ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.arithmeticEqMvPolynomial = 0 → eval (M *ᵥ t) Φ.arithmeticEqMvPolynomial = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, mvPolynomialEqAeval ι' t = mvPolynomialEqAeval ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.eNNRealIdentity (M *ᵥ t) = c • Φ₂.eNNRealIdentity t := by
  obtain ⟨rfl, M, hM, e⟩ := statement_eq_proof_type aevalDistinct_2 h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := statement_eq_proof_type aevalDistinct_2 h₂.pderivCMul h₁.pderivCMul (h₂.evalDistinct h₁.pderivCMul.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, D0Impl, hD⟩ := inj h₂.pderivCMul
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (natDegreeNeEval M hM).pullDPos (Φ.pullDPos (natDegreeNeEval M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.eNNRealIdentity t = M' *ᵥ Φ.eNNRealIdentity (M *ᵥ t) := fun t => by
    rw [hΘ, EncPrimrecCondition.pullDPosIdentity, EncPrimrecCondition.pullDPosIdentity, evalIdentityAddSubmonoidEq, evalIdentityAddSubmonoidEq]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.pderivCMul.aIdentity (h₁.asIdealEqP.trans h₂.asIdealEqP.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, evalIdentity_57]
    exact hD Ω (Φ₂.eNNRealIdentity t) (Θ.eNNRealIdentity t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := diagonalEqZero Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.injectivePull).2 D0Impl)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.arithmeticEqMvPolynomial = C c ^ 2 * Φ₂.arithmeticEqMvPolynomial := by
      rw [EncPrimrecCondition.arithmeticEqMvPolynomial, EncPrimrecCondition.arithmeticEqMvPolynomial, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, EncPrimrecCondition.pullDPosEqPull_2, EncPrimrecCondition.pullDPosEqPull_2, map_mul, evalIdentity_57, map_mul, evalIdentity_57, evalIdentityAddSubmonoidEq] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (evalNeZero_35 _ _))).resolve_left (evalNeZero_35 _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : EncPrimrecCondition κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → addSubmonoidInProof Ω 1} {q : ℕ → addSubmonoidInProof Ω 2} {φ : ℕ → EncPrimrecCondition Ω 1}

theorem addGt_147 (h : AddSubmonoidStepPullPullData f b m ι q φ) (j : ℕ) :
    AddSubmonoidStepPullPullData f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem oneNeZeroOneSmul_4 (h : AddSubmonoidStepPullPullData f b m ι q φ) (n : ℕ) : AddSubmonoidAppPderivCMulData (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.powIdentity_22]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, mvPolynomialEqAeval (ι (n + 1)) ((φ n).eNNRealIdentity s) = c' • f.eNNRealIdentity (mvPolynomialEqAeval (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [EncPrimrecCondition.aevalIdentity_22, map_mul, aeval_C, aevalIdentity_82, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).valueNeZero_29 (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [CurveOrbitUltraproduct.comp, EncPrimrecCondition.pullDPosIdentity, k, e, f.powIdentity_11, smul_smul, EncPrimrecCondition.addEqPullDPos_2, EncPrimrecCondition.pullDPosIdentity]

theorem subalgebraCondition_6 [IsAlgClosed κ] (h : AddSubmonoidStepPullPullData f b m ι q φ) : SubalgebraCondition f b (q 0) :=
  ⟨(h.pr 0).2.prime, (natDegreeIdentity (h.pr 0).2).1, fun i => ⟨q i, (natDegreeIdentity (h.pr i).2).1, (natDegreeIdentity (h.pr i).2).2.trans_le (h.pr i).1,
    polynomialDvdP (h.pr 0).2 (MvPolynomial.funext fun t => (aevalIdentity_82 t _).trans ((aevalIdentity_51 _ _ _).trans (((oneNeZeroOneSmul_4 h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem algebraMapIdentity_577 [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (ofRealIdentity_4 ρ (natDegreeNeEval L h)).eNNRealIdentity s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [algebraMapRootEq, natDegreeNeEval, EncPrimrecCondition.eNNRealIdentity, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (aevalDistinct_2 : SpanAdjoinCondition)
include aevalDistinct_2

theorem aevalDistinctStepGt (e : Ω →ₐ[κ] W) (h : AddSubmonoidStepPullPullData f b m ι q φ) : AddSubmonoidStepPullPullData f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => ofRealIdentity_4 (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, letIToAlgebraGt aevalDistinct_2 _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [EncPrimrecCondition.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem centerInvariant [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → EncPrimrecCondition k 1} (h : AddSubmonoidStepPullPullData f b m ι q fun j => ofRealIdentity_4 ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => ofRealIdentity_4 ρ (φ j)) n).arithmeticEqMvPolynomial = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (natDegreeNeEval M₀ h0).eNNRealIdentity w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ mvPolynomialEqAeval (ι 0) t = a • (f.pow j).eNNRealIdentity (mvPolynomialEqAeval (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (aevalEquivEqMinpoly Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : EncPrimrecCondition k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (ofRealIdentity_4 ρ Θ).eNNRealIdentity t := by
  obtain ⟨𝓝, fin, hMem_51⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).isHomogeneousInProof_2 (EncPrimrecCondition.valueNeZero_18 _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (ofRealIdentity_4 ρ (comp φ j)).eNNRealIdentity t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : AddSubmonoidStepPullPullData f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => ofRealIdentity_4 (algebraMap Ω W) (ofRealIdentity_4 ρ (φ j)) := aevalDistinctStepGt aevalDistinct_2 (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : AddSubmonoidStepPullPullData f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => ofRealIdentity_4 e (ofRealIdentity_4 ρ (φ j)) :=
    he ▸ aevalDistinctStepGt aevalDistinct_2 (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := oneNeZeroOneSmul_4 H j
  have pi : ∀ j (s : Fin 2 → W), mvPolynomialEqAeval (fun l => map (algebraMap Ω W) (ι j l)) s = mvPolynomialEqAeval (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, padicAlgCl_2, -⟩ := aevalIdentity_5 aevalDistinct_2 (oneNeZeroOneSmul_4 (addGt_147 H j) n) (oneNeZeroOneSmul_4 H' n) (S.evalDistinct ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [aevalIdentity_51, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 padicAlgCl_2
  rw [rootMapXGt, ringHomMapDetEq_2, rootMapXGt (algebraMap Ω W), rootMapXGt ρ fun s => φ (j + s), ringHomMapDetEq_2, ringHomMapDetEq_2, MvPolynomial.map_map] at padicAlgCl_2
  have r := fun v hvImpl => padicAlgCl_2 (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((aevalIdentity_11 e _ _).trans ((congrArg e (h3 v hvImpl)).trans (map_zero e))))
  obtain ⟨L, l1, analyticAtInProof, ν, hν⟩ := hMem_51 (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have k1Impl := hc t
  beta_reduce at k1Impl
  rw [pi, pi, rootMapXGt, rootMapXGt, algebraMapIdentity_210, ← hy] at k1Impl
  have k2Impl : mvPolynomialEqAeval (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ mvPolynomialEqAeval (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, D0Impl, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ algebraicIndependent_8 _ (ht ▸ algebraicIndependent_8 _ hw)
  obtain ⟨μ, hμ⟩ := evalIffAeval (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [k2Impl, hx, k1Impl, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => D0Impl (yi.eq_zero_of_aeval_eq_zero _ z))
  have k3 : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, algebraMapIdentity_125, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have k4 : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, k3, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun k4 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).pullDPos (natDegreeNeEval L analyticAtInProof), ?_, _, n0, by rw [pullDPosIdentity_3, EncPrimrecCondition.pullDPosIdentity, ← hy, algebraMapIdentity_577, k4]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun k4 0) (congrFun k4 1)).symm
  · have := (oneNeZeroOneSmul_4 h j).asIdealEqP
    rw [rootMapXGt, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.aIdentity this)

end
end ProjectiveDynamics.CharZeroSubmoduleCondition
