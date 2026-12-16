module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.AddBoundInr

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.PairForm
open Arithmetic.V.EffectiveForm.HeightBounds.PairMvPolynomialCondition_2
open Fintype (card)

namespace PairMvPolynomialCondition_4

theorem sqrtBound_3 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (flatAlgebraMap : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C := by
  have hd0Impl : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have differentiableOnEqExp : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hR0Impl : (0 : ℝ) ≤ R := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC hd0Impl.le
    nlinarith
  rw [div_le_iff₀ hd0Impl]
  have e1 : (m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C) * d =
      m * S + m * L + k * H + (1 / (g + 1) : ℝ) * H + C * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem addBound_60 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g) + (m + 2) * R ≤ G' g) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  obtain ⟨hb1, hb2, -, realInProof_35⟩ := PairMvPolynomialCondition_2.addBound_60 hL g
  have hG := hL.1
  refine ⟨hb1, hb2, fun m R hm hR => ?_, realInProof_35⟩
  have hg : g ≤ G^[0] g := le_rfl
  have hFInProof : G g ≤ G^[1] g := powBoundInProof_4 hG hg
  have h2 : G (G g) ≤ G^[2] g := powBoundInProof_4 hG hFInProof
  have hm2Impl : m ≤ G^[2] g := hm.trans (powBoundInProof_6 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (addLeMax_3 hG hm2Impl h2).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (addBound_4 hG g)
  have h4 : (m + 2) * R ≤ G^[3] g :=
    (addLeMax_3 hG hm1 (hR.trans hFInProof)).2.trans (powBoundInProof_6 hG (by norm_num) g)
  exact (addLeMax_3 hG h3 h4).1.trans ((powBoundInProof_6 hG (by norm_num : 4 ≤ 99) g).trans (hL.2 g))

theorem logHeightBound_14 {G' : ℕ → ℕ} (boundsInProof : PairNumberFieldCondition) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * (P.heightOneSpectrumValuation y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G' g := by
  have hzeroImpl : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hzeroImpl, logHeight_zero, zero_div]
  have := (boundsInProof P F y).2.1
  have := logHeight_nonneg y
  have := logNonneg F
  positivity

end PairMvPolynomialCondition_4

open PairMvPolynomialCondition_4 in
theorem addBoundInr_2 : LiftDualConditionCondition_4 := by
  classical
  intro hclosedInProof boundsInProof G G' hL logHeightInProof_12 typCondition_2 submonoidCondition_6 posLogInProof_3 g P T m k N f 𝒞 p q finrankInProof_22 logHeightInProof_8 hCB _ hpq F _ _ hdegImpl y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := PairMvPolynomialCondition_4.addBound_60 hL g
  by_cases hf : f = 0
  · exact Or.inr (PairMvPolynomialCondition_4.logHeightBound_14 boundsInProof hf hpq F y hy)
  obtain ⟨n, R, u, comapBound_17, hnR, hBounds_2, hBounds_3, hR, hu, hJImpl, hBounds⟩ := submonoidCondition_6 g P T m k N f 𝒞 hf logHeightInProof_8 finrankInProof_22 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (addBound_4 hG g)
  obtain ⟨hBoundedDegree_2, hBoundedDegree_3, hLeAddLeftGtMemUnionRight⟩ := posLogInProof_3 (G g) P T (Fin n) u (boundedDegree_9 hg₁ logHeightInProof_8) finrankInProof_22
    (by rw [Fintype.card_fin]; omega) (fun β i => quotOfSize hg₁ (hu β i)) hJImpl
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have liftInProof_38 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (addBound_4 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (logHeightInProof_8.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := logHeightInProof_8.1; have := addBound_4 hG g; omega
  have finInfLeD : E.FamImpl (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => algOfSize (by omega) (logHeightInProof_8.2.2.1 l)⟩
  have naturalInProof_44 : FormsNcardCondition (G g + G (G g)) E.y (comapBound_17 ∪ hBoundedDegree_2) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hBounds_2.1 hBoundedDegree_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact algOfSize (by omega) (hBounds_2.2 a ha)
    · exact algOfSize (by omega) (hBoundedDegree_3.2 a ha)
  obtain ⟨h, hCardEqBy_2, listHeightLog, hBounds_4⟩ := typCondition_2 E _ (Fin (P.M + 1)) P.x (comapBound_17 ∪ hBoundedDegree_2) finInfLeD P.hIntermediateFieldEqTop naturalInProof_44
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hH0, independentInProof_2, cardFinset⟩ := logHeightInProof_12.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => algOfSize ((hg₁.trans liftInProof_38).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (addBound_4 hG _)))) (logHeightInProof_8.2.2.1 l)) hCardEqBy_2 listHeightLog
    exact Or.inl ⟨H, hH0, boundedDegree hb2 independentInProof_2, cardFinset F y hy hyh⟩
  obtain ⟨z, hHbmax, hzx⟩ := hBounds_4 F y hy hyh
  have hvalImpl : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hLeAddLeftGtMemUnionRight F z (hdegImpl.trans hg₁) (fun a ha => hHbmax a (Finset.mem_union_right _ ha)) with hE | flatAlgebraMap
  · refine Or.inl (exceptionalInProof hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJz, hDistLeO, hgzImpl, valuationSubringInProof_10, finitePlace_19, hlowerEq⟩ := hBounds F z (fun a ha => hHbmax a (Finset.mem_union_left _ ha))
  rw [hvalImpl] at hlowerEq hgzImpl
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := hclosedInProof F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ valuationSubringInProof_10 finitePlace_19 hR hfz hy0 hJz hDistLeO
    ((boundsInProof P F y).2.2 hgzImpl) hlowerEq
  have hmem : ∀ i, f i ∈ z.A := fun i => hHbmax _ (Finset.mem_union_left _ (hBounds_3 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine logHeightBound_4 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := mvPolynomialIdentity_16 z P.x hxA (p i)
    have hj := mvPolynomialIdentity_16 z P.x hxA (p j)
    rw [hvalImpl] at hi hj
    rw [← hi.2, ← hj.2, ← algebraMapInProof_2 z hi.1 (hmem j), ← algebraMapInProof_2 z hj.1 (hmem i), hK]
  have hSumGtMatrixDet : ∑ l : Fin m, infinitePlaceMult (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i)) (valuationSubringInProof_10 l)
      (finitePlace_19 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| + (G (G g) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => flatAlgebraMap (valuationSubringInProof_10 l) (finitePlace_19 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvalImpl] at this
    exact_mod_cast this
  rw [(boundsInProof P F y).1]
  exact PairMvPolynomialCondition_4.sqrtBound_3 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR (by positivity)
        hpf hS hSumGtMatrixDet
    (by exact_mod_cast realInProof_35 m (by have := hCB.1; omega))
    (by exact_mod_cast coeffInProof_53 m R (by have := hCB.1; omega) (by omega))

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
