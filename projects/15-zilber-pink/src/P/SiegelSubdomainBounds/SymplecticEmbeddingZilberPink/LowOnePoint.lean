import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.B
open Matrix Complex SubdomainZilberPink Finset
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem mvPolynomialIdentity_4 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem colIdentity {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def matrixInProof_14 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem matrixIdentity_13 (x : Fin n → R) : ad L R x = matrixInProof_14 L R x := rfl

theorem mulIdentity_3 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  colIdentity _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem mulVecDotProductEq (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem traceIdentity (x y : Fin n → R) : x ⬝ᵥ isKillingDistinct L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, isKillingDistinct L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [isKillingDistinct, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem matrixCastEq : (isKillingDistinct L R)ᵀ = isKillingDistinct L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem addEqZero (x : Fin n → R) : (ad L R x)ᵀ * isKillingDistinct L R + isKillingDistinct L R * ad L R x = 0 := mvPolynomialIdentity_4 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity,
    mulIdentity_3, mulIdentity_3, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev idealIdentity (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem idealIdentityIdentity_2 (γ δ : GL (Fin n) ℤ) : idealIdentity R (γ * δ) = idealIdentity R γ * idealIdentity R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem idealIdentityEqOne : idealIdentity R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem idealIdentityIdentity (γ : GL (Fin n) ℤ) : idealIdentity R γ * idealIdentity R γ⁻¹ = 1 ∧ idealIdentity R γ⁻¹ * idealIdentity R γ = 1 :=
  ⟨by rw [← idealIdentityIdentity_2, mul_inv_cancel, idealIdentityEqOne], by rw [← idealIdentityIdentity_2, inv_mul_cancel, idealIdentityEqOne]⟩

theorem idealIdentityIdentity_3 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) (x : Fin n → R) :
    idealIdentity R γ * ad L R x = ad L R (idealIdentity R γ *ᵥ x) * idealIdentity R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, idealIdentity R γ * matrixInProof_14 L R (Pi.single i 1) = matrixInProof_14 L R (idealIdentity R γ *ᵥ Pi.single i 1) * idealIdentity R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * idealIdentity R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem idealIdentityIdentity_5 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) (x : Fin n → R) :
    ad L R (idealIdentity R γ *ᵥ x) = idealIdentity R γ * ad L R x * idealIdentity R γ⁻¹ := by rw [idealIdentityIdentity_3 h, mul_assoc, (idealIdentityIdentity γ).1, mul_one]

theorem idealIdentityIdentity_4 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) : (idealIdentity R γ)ᵀ * isKillingDistinct L R * idealIdentity R γ = isKillingDistinct L R := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, idealIdentityIdentity_5 h u, mul_assoc,
    idealIdentityIdentity_5 h v, ← mul_assoc (idealIdentity R γ⁻¹), ← mul_assoc (idealIdentity R γ⁻¹), (idealIdentityIdentity γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (idealIdentityIdentity γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem detNeZero (h : J₀ ∈ pts L) : (isKillingDistinct L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (isKillingDistinct L S).det = ((isKillingDistinct L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem xEqZero_2 (h : J₀ ∈ pts L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (detNeZero h) (funext fun i => by
    have := traceIdentity (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : UniformlyEncardCondition L J₀ g m)

variable (R) in
def continuousLinearMapProj_2 : (Fin n → R) →ₗ[R] matrixSymplecticGroup g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def lowOnePoint : (Fin m → R) →ₗ[R] matrixSymplecticGroup g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem castInProof_3 (x : Fin n → R) : continuousLinearMapProj_2 R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem castInProof_10 (x : Fin m → R) : lowOnePoint R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem cardEqAdd (x : Fin n → ℝ) : c.matrixInProof_73 x = (2 : ℝ) • continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c c.t := rfl

theorem injectiveInProof_30 : Function.Injective (continuousLinearMapProj_2 R c) := by
  have a : LinearIndependent ℚ fun i (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [continuousLinearMapProj_2, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem mulIdentity_146 (x y : Fin n → R) : continuousLinearMapProj_2 R c (ad L R x *ᵥ y) = continuousLinearMapProj_2 R c x * continuousLinearMapProj_2 R c y - continuousLinearMapProj_2 R c y * continuousLinearMapProj_2 R c x :=
  colIdentity _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem commuteInProof_5 (w : Fin m → R) (x : Fin n → R) : Commute (lowOnePoint R c w) (continuousLinearMapProj_2 R c x) := by
  rw [castInProof_10, castInProof_3]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.cenImpl k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem commuteInProof_14 (w w' : Fin m → R) : Commute (lowOnePoint R c w) (lowOnePoint R c w') := by
  rw [castInProof_10, castInProof_10]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.cenImpl k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem addIdentity_90 (x y : Fin n → R) (w w' : Fin m → R) : (continuousLinearMapProj_2 R c x + lowOnePoint R c w) * (continuousLinearMapProj_2 R c y + lowOnePoint R c w') -
    (continuousLinearMapProj_2 R c y + lowOnePoint R c w') * (continuousLinearMapProj_2 R c x + lowOnePoint R c w) = continuousLinearMapProj_2 R c (ad L R x *ᵥ y) := by
  simp only [mulIdentity_146, add_mul, mul_add, (commuteInProof_5 c w y).eq, (commuteInProof_5 c w' x).eq, (commuteInProof_14 c w w').eq]
  abel

theorem xEqY_11 (h : J₀ ∈ pts L) {x y : Fin n → R} {A B : matrixSymplecticGroup g R} (a : ∀ u, Commute A (continuousLinearMapProj_2 R c u))
    (b : ∀ u, Commute B (continuousLinearMapProj_2 R c u)) (e : continuousLinearMapProj_2 R c x + A = continuousLinearMapProj_2 R c y + B) : x = y := by
  refine sub_eq_zero.1 (xEqZero_2 h (mvPolynomialIdentity_4 fun u v => congrArg _ (injectiveInProof_30 c ?_)))
  rw [mulIdentity_146, zero_mulVec, map_zero, map_sub, show continuousLinearMapProj_2 R c x - continuousLinearMapProj_2 R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem toRIdentity_6 (x : Fin n → ℚ) : toR (continuousLinearMapProj_2 ℚ c x) = continuousLinearMapProj_2 ℝ c fun i => x i := by
  ext p q; simp [toR, continuousLinearMapProj_2, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toRIdentity_8 (x : Fin m → ℚ) : toR (lowOnePoint ℚ c x) = lowOnePoint ℝ c fun i => x i := by
  ext p q; simp [toR, lowOnePoint, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toRIdentity_4 (A B : matrixSymplecticGroup g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem addIff_7 (A : matrixSymplecticGroup g ℚ) : A ∈ c.prodMemF ↔ ∃ x w, A = continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (continuousLinearMapProj_2 ℚ c).range ⊔ (lowOnePoint ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (addIdentity_90 c x y w w').symm⟩ }
    have : c.prodMemF ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [castInProof_3, castInProof_10]
    exact add_mem (sum_mem fun i _ => c.prodMemF.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.prodMemF.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem toRMemSubmodule (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 c.prodMemF ↔ ∃ x w, Y = continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : submoduleInProof_2 c.prodMemF ≤ (continuousLinearMapProj_2 ℝ c).range ⊔ (lowOnePoint ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (addIff_7 c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (toRIdentity_6 c x).symm⟩, _, ⟨_, (toRIdentity_8 c w).symm⟩, (toRIdentity_4 _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [castInProof_3, castInProof_10]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem matrixMembership_8 (x : Fin n → ℝ) : c.matrixInProof_73 x ∈ submoduleInProof_2 c.prodMemF := (toRMemSubmodule c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem injectiveMatrix_4 : Function.Injective c.matrixInProof_73 := fun x y h =>
  injectiveInProof_30 c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem matrixIdentity_450 (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.matrixInProof_73 x * (continuousLinearMapProj_2 ℝ c y + lowOnePoint ℝ c w) - (continuousLinearMapProj_2 ℝ c y + lowOnePoint ℝ c w) * c.matrixInProof_73 x =
    (2 : ℝ) • continuousLinearMapProj_2 ℝ c (ad L ℝ x *ᵥ y) := by
  rw [cardEqAdd, ← map_smul, addIdentity_90, matrixIdentity_13, map_smul, smul_mulVec, map_smul, matrixIdentity_13]
theorem matrixIdentity_208 (x y : Fin n → ℝ) : c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c y - continuousLinearMapProj_2 ℝ c y * c.matrixInProof_73 x = (2 : ℝ) • continuousLinearMapProj_2 ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using matrixIdentity_450 c x y 0

theorem toSubringInProof_3 (logLeMul : ModelSequenceOfBlowupsCondition) : SiegelModularVarieties.MatrixMatrixCondition c.prodMemF := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (logLeMul g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.hAddEqZero_3 i), (h1 _).2 (c.evalEqZero_14 i)]) h)

theorem memMatrixMembership (l1 : coefficientNormImpl) : c.subringMvPolynomial_3 c.τ₀ J₀ :=
  ⟨⟨c.mem, _, matrixMembership_8 c J₀, c.ofRealIdentity⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.ofRealIdentity).symm⟩
theorem matrixMembershipSubIff (l1 : coefficientNormImpl) {τ : Pt g} {x : Fin n → ℝ} (h : τ ∈ pNeEval g) (e : ofRealIdentity τ = c.matrixInProof_73 x) : c.subringMvPolynomial_3 τ x :=
  ⟨⟨h, _, matrixMembership_8 c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem subIff_2 (logLeMul : ModelSequenceOfBlowupsCondition) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) : IntegralIdentityLogCondition c.prodMemF τ := ⟨h.1.1, toSubringInProof_3 c logLeMul, h.2 ▸ matrixMembership_8 c x⟩

theorem submoduleEqMulVecLin (l1 : coefficientNormImpl) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) :
    submoduleInProof_2 c.prodMemF ⊓ normLeSingle τ = (ad L ℝ x).mulVecLin.range.map (continuousLinearMapProj_2 ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have analyticAtGtPolynomial : ∀ A, A ∈ normLeSingle τ ↔ ofRealIdentity τ * A + A * ofRealIdentity τ = 0 := fun A => Iff.rfl
  rw [h.2] at s analyticAtGtPolynomial
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (toRMemSubmodule c A).1 a
    have e1 := matrixIdentity_450 c x y w
    have e2 := matrixIdentity_208 c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((analyticAtGtPolynomial A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(toRMemSubmodule c _).2 ⟨_, 0, ((congrArg _ (map_zero (lowOnePoint ℝ c))).trans (add_zero _)).symm⟩,
      ((normLeSingle τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((analyticAtGtPolynomial _).2 ?_)⟩
    rw [mulVecLin_apply, ← matrixIdentity_208, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (continuousLinearMapProj_2 ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem linearIndependentMemSubmodule (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) : NumberFieldMulVecCondition := fun g n m L J₀ c h => ⟨subIff_2 logLeMul (memMatrixMembership c l1), memMatrixMembership c l1, by
  rw [minpolyIdentity, submoduleEqMulVecLin l1 (memMatrixMembership c l1), ← (Submodule.equivMapOfInjective _ (injectiveInProof_30 c) _).finrank_eq]; rfl, detNeZero h, addIff_7 c,
  fun R _ _ => ⟨injectiveInProof_30 c, (injective_iff_map_eq_zero (matrixInProof_14 L R)).2 fun _ => xEqZero_2 h,
    fun x y => ⟨mulIdentity_146 c x y, mulIdentity_3 x y, traceIdentity x y, addEqZero x⟩⟩⟩

end SymplecticEmbeddingZilberPink.B
