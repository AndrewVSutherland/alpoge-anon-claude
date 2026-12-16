import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace dualInr

variable {X : Type} {g : ℕ}

theorem arithmeticIdentity_8 (C : X → MvPolynomialPolynomialConstBallData ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    Arithmetic.MilnorWood.sNeMass (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      Arithmetic.MilnorWood.sNeMass (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem powGt_4 [TopologicalSpace X] {m : ℕ} (R : SpaceMvPolynomialIsCoveringMapOnData X m) (hm : TopologicalSpaceMvPolynomial)
    (hR : R.MvPolynomialEvalCondition) (f : X → ℂ) (hf : R.MvPolynomialEvalCondition_3 f) (k : ℕ) : R.MvPolynomialEvalCondition_3 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem logGt [TopologicalSpace X] {m : ℕ} (R : SpaceMvPolynomialIsCoveringMapOnData X m) (hm : TopologicalSpaceMvPolynomial)
    (hR : R.MvPolynomialEvalCondition) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.MvPolynomialEvalCondition_3 fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.LinearIndependentCondition (expInProof_48 C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => powGt_4 R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [expInProof_48]; rw [arithmeticIdentity_8]⟩
  rw [← arithmeticIdentity_8]
  obtain ⟨p, hp, hNeInProof⟩ := hz x hx
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ hNeInProof)) 2⟩

theorem andMono_2 {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : LogCondition_2 σ φ a)
    (hχ : LogCondition_2 σ χ b) : LogCondition_2 σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, hs2Impl⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have k1Impl : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨k2Impl, k3⟩ := abs_le.mp k1Impl
  obtain ⟨k4, k5⟩ := abs_le.mp hs2Impl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem idealEqCard (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (bbImpl M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * bbImpl) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
  have hwmImpl : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * bbImpl) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * bbImpl)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * bbImpl))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * bbImpl) * hwmImpl

theorem mulLeA (σ : ℂ → X) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (bbImpl a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (hinImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * bbImpl) ≤ M)
    (ha : LogCondition_2 σ (expInProof_48 C P W) a) : -((W : ℝ) * bbImpl) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have hallImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * bbImpl) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have hmainImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * bbImpl) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [hallImpl, hinImpl, hc0, eventually_mem_nhdsWithin] with s hs sinInProof_5 hscImpl hs0
    have hs0Impl : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hupImpl : Arithmetic.MilnorWood.sNeMass (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
      simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) :=
            Finset.sum_le_sum fun p _ => idealEqCard _ s hs0Impl p.1.2 W (hP _ p.2) bbImpl _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * bbImpl)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg hs0Impl.le _)
    have hpos :
        0 < Arithmetic.MilnorWood.sNeMass (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, hNeInProof⟩ := sinInProof_5
      simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ hNeInProof)) 2⟩
    have differentiableOnEqExp := Real.log_le_log hpos hupImpl
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hs0Impl _).ne', Real.log_rpow hs0Impl] at differentiableOnEqExp
    have hc := (abs_le.mp hscImpl).1
    simp only [expInProof_48] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * bbImpl < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have logHeightLeFinrank := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * bbImpl)) - 1))
  obtain ⟨s, h1, h2⟩ := (hmainImpl.and logHeightLeFinrank).exists
  have h3 : 2 * (a + W * bbImpl) * ((Real.log K + c0) / (2 * (a + W * bbImpl)) - 1) ≤
      2 * (a + W * bbImpl) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * bbImpl) * ((Real.log K + c0) / (2 * (a + W * bbImpl))) = Real.log K + c0 := by
    have hNeInProof : a + W * bbImpl ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem sMembership_17 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem sizeNonneg_2 [TopologicalSpace X] (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) (hX : TopologicalSpaceCondition_4) {n W : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedCondition) (hN : TopologicalSpacePosFibreData U C G ψ) (hW : ArithmeticGenusCondition_6 U C P W)
    (submoduleResidueField : SpaceMvPolynomialIsCoveringMapOnData X 1) (hClosureMembership : submoduleResidueField.MvPolynomialEvalCondition) (hsub : submoduleResidueField.Ω ⊆ U.Ω)
    (hp : ∀ i, submoduleResidueField.MvPolynomialEvalCondition_3 fun y => U.p y i) :
    0 ≤ submoduleResidueField.transcendentalEqFinrank (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - expInProof_48 C P W) := by
  obtain ⟨subgroupSubgroupEquiv_5, hMod, -, initInProof_2⟩ := (hE.iooNeHasDerivAt (n + 1) X U hU.1).2 1 X submoduleResidueField id hClosureMembership continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), submoduleResidueField.MvPolynomialEvalCondition_3 fun x => (C x).c j w := fun j w => hMod _ (hN.detIdentityZeroLeOne j w)
  have hψ : submoduleResidueField.ContinuousOnClosedBallCondition ψ := initInProof_2 ψ hN.powDvdIdeal
  have hNl : TopologicalSpacePosFibreData submoduleResidueField C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (subgroupSubgroupEquiv_5 σ hσ)⟩
  have transcendentalAlgebraMap_9 : submoduleResidueField.LinearIndependentCondition (expInProof_48 C P W) :=
    logGt submoduleResidueField hL.detIdentityZeroLeOne hClosureMembership C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : submoduleResidueField.ContinuousOnClosedBallCondition ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - expInProof_48 C P W) := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span transcendentalAlgebraMap_9)
  obtain ⟨k, hTopIdentity_59, e, σ, r, shrinkInProof⟩ := hL.topIdentity X submoduleResidueField hClosureMembership
  obtain ⟨b, v, hsum, hbv⟩ := hX g X submoduleResidueField C G ψ k hTopIdentity_59 e σ r hClosureMembership shrinkInProof hNl
  obtain ⟨-, -, -, e4, e5, -, -⟩ := hL.sliceInProof_2 X submoduleResidueField k hTopIdentity_59 e σ r hClosureMembership shrinkInProof
  choose a ha using fun i => e4 (expInProof_48 C P W) i (Submodule.subset_span transcendentalAlgebraMap_9)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have hgeImpl : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := shrinkInProof.2.2.1 i
    refine mulLeA (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [sMembership_17 he shrinkInProof.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.detIdentityZeroLeOne 1 X submoduleResidueField hClosureMembership).2.2.2.2.2.2.2.2 _ hβ).1
  have hdegImpl := e5 _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => andMono_2 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X submoduleResidueField hClosureMembership).1 _ _ hdegImpl]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hgeImpl i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hWt : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum hPolynomialGtAlgebraMap
  rw [e1, hWt]
  rw [e2] at h1
  nlinarith

theorem sizeNonneg_3 [TopologicalSpace X] (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) (hX : TopologicalSpaceCondition_4) {n W : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedCondition) (hN : TopologicalSpacePosFibreData U C G ψ) (hW : ArithmeticGenusCondition_6 U C P W)
    (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (J : X → ℂ) (hV : U.CoeffCondition_4 V J) :
    0 ≤ V.sSupEvalIdentity (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - expInProof_48 C P W) := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.sSupEvalIdentity
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in evalIdentity_9 n,
      (V.aevalNeIdeal L).transcendentalEqFinrank ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - expInProof_48 C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, mvPowerSeriesPderiv, -⟩, hEquivFin_2, -⟩ := hV
  have hLogBound_36 := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, hLbImpl, hBaseChangeIdentity_2, -, -, hLLeM, -⟩ := (hb'.and hLogBound_36).exists
  rw [← hLbImpl]
  have measurableSetInProof_34 : ∀ i, U.MvPolynomialEvalCondition_3 fun x => U.p x i := fun i => by
    simpa using (hL.detIdentityZeroLeOne (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine sizeNonneg_2 hL hE hX U C G ψ P hU hN hW (V.aevalNeIdeal L) hBaseChangeIdentity_2 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [mvPowerSeriesPderiv] at hx'
    exact hx'.1
  · intro i
    exact hLLeM _ (hEquivFin_2 _ (measurableSetInProof_34 i))

theorem powDvdIdeal [TopologicalSpace X] (hL : ModelCondition) {n W : ℕ}
    (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (C : X → MvPolynomialPolynomialConstBallData ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedCondition) (hN : TopologicalSpacePosFibreData U C G ψ) (hW : ArithmeticGenusCondition_6 U C P W) :
    U.ContinuousOnClosedBallCondition ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - expInProof_48 C P W) := by
  have transcendentalAlgebraMap_9 := logGt U hL.detIdentityZeroLeOne hU.1 C P W hN.detIdentityZeroLeOne hW.2.2
  have hψ := hN.powDvdIdeal
  unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span transcendentalAlgebraMap_9)

end dualInr

theorem dualInr : ModelConditionCondition_71 := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (dualInr.powDvdIdeal hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => dualInr.sizeNonneg_3 hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end Arithmetic.MilnorWood.FormsL2Norm
