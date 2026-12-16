module

public import P.ResidueBoxFamilies.FamilyOperations.Box
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

def NumberFieldFinrankCondition_9 (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : MatrixInProof, P.SubringLamCondition m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : NeZeroFamZModCellData w sc q (P.of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure mvPolynomialInProof_2 (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (P : σ → MatrixInProof) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, NeZeroFamZModCellData w sc (q α) ((P α).of_applyInProof h η)
  good : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)
  y : FamImpl w (Box q)
  rat : RationalPointInProof y R D o
  isOpenMemTarget : CondSuccCondition y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def BGtIsAdmissibleSubData (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : FamImpl w (Box q)) (P₁ : σ → MatrixInProof)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.AtTopMeasureCondition sc (q₁ α) ((P₁ α).of_applyInProof h η),
    Le zMod_2 y (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))

namespace InjectiveElimCondition

variable {Pl rInProof_4 : Type} [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ) {q : σ → ℕ}

def pairIndicatorIdentity (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def boxInProof_7 (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.pairIndicatorIdentity v X π = 0 then 0 else 1

def matrixInProof_10 (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def SignIdentityWittVectorCondition (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def boxInProof_2 (a : ℕ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def boxInProof_8 (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.boxInProof_2 a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.boxInProof_8 a w X' π : ℤ) : ZMod (q α)) else ((e.boxInProof_2 a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem cardIdentity_155 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) :
    Fintype.card (Box (e.matrixInProof_10 a q)) = Fintype.card (Box q) := by
  haveI : Fintype rInProof_4 := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.matrixInProof_10 a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [matrixInProof_10, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem injectiveInProof_220 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have hMulEqLeCeil_2 : ∀ π, e.matrixInProof_10 a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [matrixInProof_10, lo, Equiv.symm_apply_apply]
  have hPowEqBy_247 : ∀ π, e.matrixInProof_10 a q (e.up π) = a * q (e.up π) := fun π => by
    simp [matrixInProof_10, up, Equiv.symm_apply_apply]
  have hlowImpl : ∀ (Z : Box (e.matrixInProof_10 a q)) (π : Pl), e.boxInProof_2 a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (hMulEqLeCeil_2 π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [boxInProof_2]
    nlinarith
  have hL : ∀ π, e.boxInProof_2 a X π = e.boxInProof_2 a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hlowImpl X π), ZMod.val_cast_of_lt (hlowImpl Y π)] at h'
  have hIcoMembership_2 : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [boxInProof_2] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have e3Impl : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨e3Impl, ?_⟩
      rw [e3Impl] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have valuationInProof_86 := hL π
    obtain ⟨hlo, hmodImpl⟩ := hIcoMembership_2 π
    simp only [boxInProof_8, valuationInProof_86, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have hBox_9 : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (hPowEqBy_247 π))
    have hBox_10 : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (hPowEqBy_247 π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt hBox_9, ZMod.val_cast_of_lt hBox_10] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, hmodImpl]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (hIcoMembership_2 π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.matrixInProof_10 a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [matrixInProof_10, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem bijectiveBijectiveIffInjectiveAnd [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (w : ℤ) :
    SubmoduleCondition_3 (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.injectiveInProof_220 ha w, e.cardIdentity_155 ha⟩
  exact ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.ofBijective _ hb)

def boxInProof_9 (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def boxInProof_6 (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) : Pl → Fin 3 := fun π =>
  if e.boxInProof_9 a w X' π = 0 then 0 else if e.boxInProof_9 a w X' π = 1 then 1 else 2

def boxInProof_4 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.BoxCondition_3 α then 0 else X α

def mvPowerSeries_5 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.BoxCondition_3 α then X α else 0

def famBox_2 [∀ α, NeZero (q α)] (v : ℤ) (y : FamImpl w (Box q)) : FamImpl w (Box q) :=
  distDistBound 1 (e.boxInProof_7 v) (comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) y)

def famBox_7 [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.SignIdentityWittVectorCondition a q) [∀ α, NeZero (e.matrixInProof_10 a q α)] (y : FamImpl w (Box q)) :
    FamImpl w (Box (e.matrixInProof_10 a q)) :=
  toExtLeMatrix 1 e.boxInProof_4 e.mvPowerSeries_5
    (distDistBound 1 (e.boxInProof_6 a wi)
      (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi)
        (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.famBox_2 (ν v) y)))

def existsMatrixTrace (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def matrixInProof_254 (P : σ → MatrixInProof) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → MatrixInProof := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end InjectiveElimCondition

end ArtinLSeries.BoxShearEstimates
