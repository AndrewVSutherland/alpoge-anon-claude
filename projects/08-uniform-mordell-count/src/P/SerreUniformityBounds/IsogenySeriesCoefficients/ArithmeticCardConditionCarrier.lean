module

public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries.OrderOfMkTraceFinTwoOfTheory

open Matrix MulAction

open scoped MatrixGroups Classical

section galoisField_3

variable {F : Type*} [Field F]

noncomputable def matrixInProof_644 (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def CorollariesCondition_552 (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma matrixEqSub_8 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    matrixInProof_644 A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_644, trace_fin_two] <;> field_simp <;> ring

lemma matrixEqZero_71 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (matrixInProof_644 A).trace = 0 := by
  rw [matrixEqSub_8 h2, trace_fin_two_of]
  ring

lemma aEqTrace (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + matrixInProof_644 A := by
  simp [matrixInProof_644]

lemma matrixIdentity_958 (A : Matrix (Fin 2) (Fin 2) F) :
    A * matrixInProof_644 A = matrixInProof_644 A * A := by
  simp [matrixInProof_644, mul_sub, sub_mul]

lemma mulEqDet_6 {J : Matrix (Fin 2) (Fin 2) F} (hJImpl : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at hJImpl
  have h11Impl : J 1 1 = -J 0 0 := by linear_combination hJImpl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, h11Impl] <;> ring

lemma jEqMatrix (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : CorollariesCondition_552 A) (hJImpl : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • matrixInProof_644 A := by
  rw [trace_fin_two] at hJImpl
  have h11Impl : J 1 1 = -J 0 0 := by linear_combination hJImpl
  have mulIdentity_22 := congrFun (congrFun hc 0) 0
  have hPermIdentity := congrFun (congrFun hc 0) 1
  have subNeZero := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h11Impl] at mulIdentity_22 hPermIdentity subNeZero
  rw [matrixEqSub_8 h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11Impl] <;> field_simp <;>
      (first
        | linear_combination hPermIdentity
        | linear_combination -hPermIdentity
        | linear_combination mulIdentity_22)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11Impl] <;> field_simp <;>
      (first
        | linear_combination subNeZero
        | linear_combination -subNeZero
        | linear_combination mulIdentity_22
        | linear_combination -mulIdentity_22)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11Impl] <;> field_simp <;>
      (first
        | linear_combination subNeZero
        | linear_combination -subNeZero
        | linear_combination hPermIdentity
        | linear_combination -hPermIdentity
        | ring)

end galoisField_3


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma zModNeZero_14 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma existsZMod_9 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma gMemSubgroup_2 {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma notOrNotNot_2 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : CorollariesCondition_552 g.1 := by
  by_contra h
  simp only [CorollariesCondition_552, not_or, not_not] at h
  obtain ⟨h01Impl, h10Impl, hd⟩ := h
  apply hg
  refine gMemSubgroup_2 (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01Impl, h10Impl, hd]

lemma matrixIdentity_1158 {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma matrixNeZero_55 (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (hDerivativeIdentity_2 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (matrixInProof_644 g.1).det ≠ 0 := by
  have h2 := zModNeZero_14 hp
  intro hdetImpl
  set T := matrixInProof_644 g.1 with hTdef
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [mulEqDet_6 (matrixEqZero_71 h2 _), hdetImpl]
    simp
  have hT0Impl : T ≠ 0 := by
    intro h0
    apply hg
    refine gMemSubgroup_2 s ?_
    rw [aEqTrace g.1, ← hTdef, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have hpowImpl := matrixIdentity_1158 (s := s) hT k
  rw [← aEqTrace, ← hk] at hpowImpl
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at hpowImpl
  have htrImpl := congrArg Matrix.trace hpowImpl
  rw [trace_add, trace_smul, trace_smul, matrixEqZero_71 h2, trace_one] at htrImpl
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at htrImpl
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (htrImpl.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at hpowImpl
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact hpowImpl.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (hpowImpl | hpowImpl) | hpowImpl
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at hpowImpl
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, hDerivativeIdentity_2⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact hpowImpl.trans hdvd
  · exact pow_ne_zero k hs0 hpowImpl
  · exact hT0Impl hpowImpl

noncomputable scoped instance instGaloisField : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma mulEqAlgebraMap_6 (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have hNeInProof : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hexpImpl : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, hexpImpl, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar hNeInProof).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section ValuationConditionCondition

variable {p : ℕ} [Fact p.Prime]

noncomputable def zModGaloisField (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma algebraMapIdentity_200 (g : GL (Fin 2) (ZMod p)) :
    (zModGaloisField p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def ValuationSubringWithZeroCondition (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (zModGaloisField p h).1 * J = J * (zModGaloisField p h).1

abbrev ArithmeticCardConditionCarrier (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // ValuationSubringWithZeroCondition G J}

lemma mulInvInvMul {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (hJImpl : ValuationSubringWithZeroCondition G J) (g : G) :
    ValuationSubringWithZeroCondition G ((zModGaloisField p g).1 * J * (zModGaloisField p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, hZImpl, hc⟩ := hJImpl
  set A := zModGaloisField p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply hZImpl
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (zModGaloisField p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (zModGaloisField p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (zModGaloisField p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (ArithmeticCardConditionCarrier G) where
  smul g J := ⟨(zModGaloisField p g).1 * J.1 * (zModGaloisField p g)⁻¹.1, mulInvInvMul J.2 g⟩
  one_smul J := Subtype.ext (by
    change (zModGaloisField p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (zModGaloisField p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (zModGaloisField p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (zModGaloisField p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (zModGaloisField p g).1 * ((zModGaloisField p h).1 * J.1 * (zModGaloisField p h)⁻¹.1) * (zModGaloisField p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma cMFieldPropertiesEq {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : ArithmeticCardConditionCarrier G) :
    (g • J).1 = (zModGaloisField p g).1 * J.1 * (zModGaloisField p g)⁻¹.1 := rfl

lemma mulIff_28 {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : ArithmeticCardConditionCarrier G) :
    g • J = J ↔ (zModGaloisField p g).1 * J.1 = J.1 * (zModGaloisField p g).1 := by
  have hAB : (zModGaloisField p g).1 * (zModGaloisField p g)⁻¹.1 = 1 := (zModGaloisField p g).mul_inv
  have hBA : (zModGaloisField p g)⁻¹.1 * (zModGaloisField p g).1 = 1 := (zModGaloisField p g).inv_mul
  rw [Subtype.ext_iff, cMFieldPropertiesEq]
  constructor
  · intro h
    calc (zModGaloisField p g).1 * J.1 = (zModGaloisField p g).1 * J.1 * (zModGaloisField p g)⁻¹.1 * (zModGaloisField p g).1 := by
          rw [mul_assoc _ (zModGaloisField p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (zModGaloisField p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma negMulNegTraceNeg {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (hJImpl : ValuationSubringWithZeroCondition G J) : ValuationSubringWithZeroCondition G (-J) := by
  obtain ⟨h1, h2, h, hG, hZImpl, hc⟩ := hJImpl
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, hZImpl,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end ValuationConditionCondition

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma galoisFieldNeZero (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (zModNeZero_14 hp)
  rwa [map_ofNat] at this

lemma matrixIdentity_808 (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (matrixInProof_644 g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      matrixInProof_644 (zModGaloisField p g).1 := by
  rw [matrixEqSub_8 (zModNeZero_14 hp), matrixEqSub_8 (galoisFieldNeZero hp),
    algebraMapIdentity_200]
  ext i j
  have hAlgebraMapEqMapOfNat : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, hAlgebraMapEqMapOfNat]

lemma algebraMapZMod_2 {g : GL (Fin 2) (ZMod p)} (hg : CorollariesCondition_552 g.1) :
    CorollariesCondition_552 (zModGaloisField p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [CorollariesCondition_552, algebraMapIdentity_200, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma matrixIff_29 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ ValuationSubringWithZeroCondition G (c • matrixInProof_644 (zModGaloisField p h).1) ∧
      ∀ J : ArithmeticCardConditionCarrier G, h • J = J ↔ (J.1 = c • matrixInProof_644 (zModGaloisField p h).1 ∨
        J.1 = -(c • matrixInProof_644 (zModGaloisField p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (matrixInProof_644 (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := matrixNeZero_55 hp hG h.2 hh
  obtain ⟨c, hc⟩ := mulEqAlgebraMap_6 hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := matrixInProof_644 (zModGaloisField p h).1 with hT
  have h2 := galoisFieldNeZero hp
  have hTraceIdentity_12 : T.trace = 0 := matrixEqZero_71 h2 _
  have hDetDistinct_6 : T.det = φ D := by
    rw [hT, ← matrixIdentity_808 hp, hD, RingHom.map_det]
    rfl
  have hTT : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [mulEqDet_6 hTraceIdentity_12, hDetDistinct_6]
  have hMvPolynomialEqAlgebraMap_2 : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have hComputableGt : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ hMvPolynomialEqAlgebraMap_2]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hComputableGt
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, hTT, smul_smul]
  have hcomm : (zModGaloisField p h).1 * T = T * (zModGaloisField p h).1 := matrixIdentity_958 _
  have valuationWithZero_4 : ValuationSubringWithZeroCondition G (c • T) :=
    ⟨by rw [hsq, hComputableGt, one_smul], by rw [trace_smul, hTraceIdentity_12, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, valuationWithZero_4, fun J => ?_⟩
  rw [mulIff_28]
  constructor
  · intro hJImpl
    obtain ⟨c', hc'⟩ := jEqMatrix h2
      (algebraMapZMod_2 (notOrNotNot_2 hh)) J.2.2.1 hJImpl
    have hJJ := J.2.1
    rw [hc', hsq] at hJJ
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun hJJ 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr hMvPolynomialEqAlgebraMap_2) (e1.trans hComputableGt.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (hJImpl | hJImpl) <;> rw [hJImpl]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma cardIdentity_92 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (ArithmeticCardConditionCarrier G) h) = 2 := by
  obtain ⟨c, hc0, valuationWithZero_4, hfix⟩ := matrixIff_29 hp hG h hh
  set P : ArithmeticCardConditionCarrier G := ⟨_, valuationWithZero_4⟩ with hP
  set Q : ArithmeticCardConditionCarrier G := ⟨_, negMulNegTraceNeg valuationWithZero_4⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • matrixInProof_644 (zModGaloisField p h).1 = -(c • matrixInProof_644 (zModGaloisField p h).1) :=
      congrArg Subtype.val e
    have h0 : c • matrixInProof_644 (zModGaloisField p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • matrixInProof_644 (zModGaloisField p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (galoisFieldNeZero hp)
    have h1 := valuationWithZero_4.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have hsetImpl : fixedBy (ArithmeticCardConditionCarrier G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hsetImpl, Set.ncard_pair hPQ]

lemma jIdentity_10 (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : ArithmeticCardConditionCarrier G) :
    g • J = J := by
  rw [mulIff_28]
  obtain ⟨a, ha⟩ := existsZMod_9 hg
  have hmapImpl : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [algebraMapIdentity_200, hmapImpl, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end Corollaries.OrderOfMkTraceFinTwoOfTheory
