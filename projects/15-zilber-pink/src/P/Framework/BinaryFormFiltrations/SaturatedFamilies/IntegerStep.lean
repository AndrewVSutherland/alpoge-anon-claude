module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ScalarColumnImage
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.NotInPrime
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PowIdentity
public import P.CellFunctionalCalculus.CellStabilisers.IsComplStep
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem powIdentity_320 {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = stabInProof_2 K (-1) (-1) n H := by
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hdivImpl : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, powIdentity_115 K p, hdivImpl, powIdentity_128 K p _ hn]
  simp only [stabInProof_2]
  ring_nf

variable (T : ComplIsComplStepRevData M) (G : SubalgebraEndIdemSupportIdentityData_2 M) {idealMvPolynomial_2 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem valLeNotInPrime (h₁ : ∀ i, G.valuationStrictBound_2 i ≤ idealMvPolynomial_2 i) (h₂ : ∀ i, idealMvPolynomial_2 i ≤ G.valuationStrictBound_2 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hgeImpl : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.oneLeFinrank (H + 1))
    (hIcoMembership_2 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ idealMvPolynomial_2 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ notInPrime G idealMvPolynomial_2 N := by
  rw [SubmoduleSystem.Sub.iffSub_2]
  intro x hx
  rw [iffIffSub_3] at hx ⊢
  obtain ⟨f, hf, hs⟩ := valIffSum.1 hx
  rw [subIff_18] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := sumMemNotInPrime G h₁ h₂ (f := f) (c := stabInProof_2 K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (hALe ((T.x₀.anti ?_).trans (hgeImpl H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (powIdentity_320 p hn h h'))
      refine .inr (.inl (hALe ((T.x'.anti ?_).trans (hIcoMembership_2 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.instMulIdentityCard _).1 _)]
  exact add_mem (hALe le_sup_left (hf.2 _)) (hALe le_sup_right key)
end Integer

theorem relLeCard (f : M.toSubmoduleSystem.subalgebraEnd) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.subInProof_3 f ≤ P' ⊔ B) :
    RealValuedLattice.rel (P.subInProof_3 f : M.Sub Unit) P' ≤ rank P - rank Y + rank B := by
  have hYBound : Y.subInProof_3 f ≤ P.subInProof_3 f := (SubmoduleSystem.Sub.galoisConnectionSub f).monotone_l hY
  have h₁ : RealValuedLattice.rel (P.subInProof_3 f : M.Sub Unit) (Y.subInProof_3 f) = rank (P.subInProof_3 f) - rank (Y.subInProof_3 f) := by
    rw [RealValuedLattice.rel, inf_eq_right.2 hYBound]; rfl
  have h₂ : RealValuedLattice.rel (Y.subInProof_3 f : M.Sub Unit) P' ≤ rank B := by
    refine (RealValuedLattice.relBound_3 h P').trans ?_
    rw [RealValuedLattice.relEqSub_2, sup_right_comm, sup_idem, subCardEq, subCardEq]
    linarith [addBound_38 P' B]
  linarith [RealValuedLattice.relBound_2 (P.subInProof_3 f : M.Sub Unit) (Y.subInProof_3 f) P', infLeInfRightSub f hY]

theorem stepIdentity_15 (R : ℕ) (z : M.F) (m : ℤ) :
    (roundedTruncation R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  norm_cast

theorem zIdentityLeStep {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (roundedTruncation R z).step m ≤ z.step m := by
  rw [stepIdentity_15]
  split_ifs <;> simp_all; omega

theorem stepLeZIdentity {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (roundedTruncation R z).step m := by
  rw [stepIdentity_15]
  split_ifs <;> simp

structure SubringGenEvalCanData (M : FiniteMassSubmoduleSystem.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : SubalgebraEndIdemSupportIdentityData_2 M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.oneLeFinrank i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.valuationStrictBound_2 i = L'.step (-(i * h))

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData M)

theorem isComplMvPolynomial {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((roundedTruncation R (Λ • S.L₀)).step m) ((roundedTruncation R ((Λ • S.L').shift 1)).step (1 - m)) := by
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [stepIdentity_15, stepIdentity_15]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [L2Filtration.stepBoundInProof hΛ, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

def lab {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : ComplIsComplStepRevData M :=
  ⟨roundedTruncation R (Λ • S.L₀), roundedTruncation R ((Λ • S.L').shift 1), roundedTruncation R (Λ • S.L₁), R, rangeStepIdentity _ _,
    rangeStepIdentity _ _, rangeStepIdentity _ _, S.isComplMvPolynomial hΛ R⟩

def idealMvPolynomial_2 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem relLeLab {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (monicInProof_36 : 0 < W) (hWLePow : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (hvImpl : v ≠ 0) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (radius (S.lab hΛ R).x₁ ^ 2 - radius ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) ^ 2) / 2 / W ^ 2 + rank (notInPrime S.G (S.idealMvPolynomial_2 θ) N) := by
  set T := S.lab hΛ R
  have hRestrictScalarsEqBy : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast monicInProof_36) hRestrictScalarsEqBy.le
  have logHeightInProof_14 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLePow) hRestrictScalarsEqBy
  have hPowIdentity_238 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWLePow
  have h₁ : ∀ i, S.G.valuationStrictBound_2 i ≤ S.idealMvPolynomial_2 θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.idealMvPolynomial_2 θ i ≤ S.G.valuationStrictBound_2 (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have hgeImpl : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.oneLeFinrank (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (zIdentityLeStep (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [L2Filtration.stepBoundInProof hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have hIcoMembership_2 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.idealMvPolynomial_2 θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (zIdentityLeStep (R := R) ((Λ • S.L').shift 1) (by linarith)).trans_eq ?_
    rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hΛ, SubringGenEvalCanData.idealMvPolynomial_2]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have depInProof_134 : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have hFu : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.scalarColumnImageStrictBound hvImpl (s₀ := s₀) monicInProof_36 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [ComplIsComplStepRevData.scalarColumnImage, hl] at hc
  have hSubalgebraEqUnfold : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((L2Filtration.stepBoundInProof hΛ S.L₁ _).symm.le.trans (stepLeZIdentity _ (by omega)))
    rw [div_le_iff₀ hRestrictScalarsEqBy]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have logHeightInProof_11 : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (zIdentityLeStep (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [L2Filtration.stepBoundInProof hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ hRestrictScalarsEqBy, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := valLeNotInPrime p T S.G h₁ h₂ hn hR hgeImpl hIcoMembership_2 (d := u + 1) (by omega) (F - a)
  have key := relLeCard _ (valBound _ _) (hY.trans (sup_le_sup_right logHeightInProof_11 _))
  have mono := RealValuedLattice.relBound_3 ((SubmoduleSystem.Sub.galoisConnectionSub (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))).monotone_l hSubalgebraEqUnfold)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end SubringGenEvalCanData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
