import P.PureShimuraVarieties.LieLattices.Ext
import P.PureShimuraVarieties.AdicGaloisImages.NormMulLeProperSpace
import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.ContinuousOnPiNormIntLeOneTheory
open Matrix Filter Topology PureShimura.L
open SubgroupZModCondition (isAlgebraicIff)
variable {n : ℕ} {L : LieLattice n}

theorem intermediateFieldBound (A : FlipCondition n ℤ) (m : ℕ) : ∃ C : FlipCondition n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem valuationBound_18 (C : FlipCondition n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : FlipCondition n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : FlipCondition n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : FlipCondition n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (zModNatCastEqZeroIff_3 e1.symm))
where zModNatCastEqZeroIff_3 {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem s3Impl (S T : FlipCondition n ℤ) (h : S.det ≠ 0) (b : MatrixMvPolynomialCondition n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem castRingHomIdentity (b : MatrixMvPolynomialCondition n K) (m : ℕ) : m ≠ 0 → ∀ A : FlipCondition n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have e3Impl : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, e3Impl] at e
      have e4 := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at e4
      exact s3Impl _ _ (valuationBound_18 _ (by norm_num)) b e4
    · obtain ⟨C, e1⟩ := intermediateFieldBound A m
      rw [e1] at e
      exact s3Impl _ _ (valuationBound_18 C h) b e

def submoduleInProof_31 (V : Set (MatrixMvPolynomialCondition n K)) (V' : Submodule K (MatrixMvPolynomialCondition n K)) : Submodule K (FlipCondition n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem mapMatrixIdentity_9 (γ : memPts n) : (isAlgebraicIff γ.1).map (Rat.cast : ℚ → K) = idealIdentity K γ := by
  ext i j; simp [isAlgebraicIff]

theorem sMembership_5 {Γ : Subgroup (memPts n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = isAlgebraicIff γ.1 - 1})
    (S : Submodule K (FlipCondition n K)) (hS : ∀ γ ∈ Γ, idealIdentity K γ - 1 ∈ S) (y : MatrixMvPolynomialCondition n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = isAlgebraicIff γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← mapMatrixIdentity_9] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem aevalEqPolynomial {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) (X : FlipCondition n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → FlipCondition n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ MvPolynomialIsHomogeneousCondition L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine existsIsUnitTraceLinearMap hJImpl fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (matrixInProof_14 L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : FlipCondition n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, addIdentity_2, matrixMapSmulEq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open IsRegularIsAdicCompleteCondition

variable (l) in
def mvPolynomialIdentity_8 (Γ : Subgroup (memPts n)) : Submonoid (FlipCondition n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = idealIdentity ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, idealIdentityEqOne.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (idealIdentityIdentity_2 γ δ).symm⟩

theorem zeroLeOnePadic (Γ : Subgroup (memPts n)) : Bd (mvPolynomialIdentity_8 l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(normLeHouse zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, idealIdentityIdentity γ⟩

theorem idealMembership_2 : StdSingleCondition := by
  intro D l _ Γ le sp
  have auImpl : ∀ γ ∈ Γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ expSym 3 γ.1 1 := fun γ m => ((canonicalHeights D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ mvPolynomialIdentity_8 l Γ, MvPolynomialIsHomogeneousCondition D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact idealIdentityIdentity_3 (auImpl γ m).1
  have valuationLePow := zeroLeOnePadic (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (MatrixMvPolynomialCondition D.n ℚ_[l]), ∀ x, x ∈ W ↔ Tn l (mvPolynomialIdentity_8 l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(aevalNeElim l (mvPolynomialIdentity_8 l Γ)).comap (matrixInProof_14 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ submoduleInProof_31 (W : Set (MatrixMvPolynomialCondition D.n ℚ_[l])) W := sMembership_5 sp _ fun γ m x valuationBound => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) valuationBound
    rw [idealIdentityIdentity_5 (auImpl γ m).1]
    exact ((hW x).1 valuationBound).conj valuationLePow ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (idealIdentityIdentity γ).1
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b submoduleInProof_8 => by
    have k1Impl : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w toSubmoduleInProof_3 =>
      eq_zero_of_mulVec_eq_zero (detNeZero (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := vecMulTransposeDotProductMulVecEq (L := D.L) w (Pi.single i 1) b
        rw [mulVecDotProductEq, neg_dotProduct, (oneMemPow W b).1 submoduleInProof_8 _ (id _ w toSubmoduleInProof_3), neg_inj] at e
        simpa using e.symm)
    have k2Impl : ∀ y, ad D.L ℚ_[l] y ∈ submoduleInProof_31 {b} ⊥ := sMembership_5 sp _ fun γ m x valuationBound => by
      obtain rfl : x = b := valuationBound
      obtain ⟨j, j0Impl, disjointCen⟩ := finrankEqSubmodule valuationLePow ⟨γ, m, rfl⟩ (pow_pos (tendstoGtAtTop (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := logLeNatAbs (l := l) disjointCen.le
      have measureInProof_2 : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ mvPolynomialIdentity_8 l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show idealIdentity ℚ_[l] γ ∈ mvPolynomialIdentity_8 l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := aevalEqPolynomial D.mem X _ a (fun k => ⟨pow_ne_zero k analyticAtInProof, hm _ (measureInProof_2 k)⟩) tendstoGtAtTop_10 a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (k1Impl w ((hW w).2 (Tn.filterUpwardsMetric measureInProof_2 a2))) i)
      have e2 : (idealIdentity ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (auImpl γ m).2
      have e3Impl : γ.1 - 1 = (3 : ℤ) • (of A : FlipCondition D.n ℤ) := Matrix.ext fun p q => hA p q
      have e4 := castRingHomIdentity x j j0Impl.ne' (of A) (by rw [← e3Impl, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← e3Impl, map_sub, map_one] at e4
      exact e4
    refine xEqZero_2 D.mem (mvPolynomialIdentity_4 fun u v => ?_)
    rw [mulVecDotProductEq, show ad D.L ℚ_[l] v *ᵥ b = 0 from k2Impl v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← powBoundInProof W, oneMemPow]
    intro x valuationBound
    rw [z x valuationBound, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := IsRegularIsAdicCompleteCondition.idealMembership_2 (l := l) valuationLePow {g | MvPolynomialIsHomogeneousCondition D.L g} (fun g m x valuationBound => (hm g m).mul valuationBound) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := aevalEqPolynomial D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g elimMono d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g elimMono.2 ((normIff_3 e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [canonicalHeights_3, mapMatrixIdentity_9]
  exact (normIff_3 e').1 d'

end PureShimura.E.ContinuousOnPiNormIntLeOneTheory
