import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankFinrankPos2
import P.NumberFieldHouses.PlaneModels.AbcStatementIdentity

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

private theorem valueNonneg_18 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem oneBound_11 (K : Type) [Field K] [NumberField K] : 1 ≤ cfInProof_2 K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ cfInProof K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold cfInProof_2
  nlinarith

private theorem supportLeTotalDegree {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ finsuppAntidiagIffDegree ∈ G.support, ∀ k, finsuppAntidiagIffDegree k ≤ δ := fun finsuppAntidiagIffDegree hmo k =>
    ((Finsupp.le_degree k finsuppAntidiagIffDegree).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun finsuppAntidiagIffDegree => (finsuppAntidiagIffDegree 0, finsuppAntidiagIffDegree 1)) (fun finsuppAntidiagIffDegree hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle finsuppAntidiagIffDegree hmo 0), Nat.lt_succ_of_le (hle finsuppAntidiagIffDegree hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def negLeNegTransLt {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : PlaneModel.ModelInProof K δ Λ) : PlaneModel.ModelInProof K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, PlaneModel.SizedImpl (K := K) P n Λ → PlaneModel.SizedImpl P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem supportCoeff_15 : NumberFieldPlaneModelCondition_2 := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := finrankFinrankPos_9 K _ G.support fun finsuppAntidiagIffDegree => G.coeff finsuppAntidiagIffDegree
  set L := ∑ finsuppAntidiagIffDegree ∈ G.support, AbcStatement.ht (G.coeff finsuppAntidiagIffDegree) + 2 * cfInProof_2 K with hLdef
  have hH0 : 0 ≤ H := (valueNonneg_18 _).trans (hH 0)
  have hfE := oneBound_11 K
  have hS : ∑ finsuppAntidiagIffDegree ∈ G.support, AbcStatement.ht (G.coeff finsuppAntidiagIffDegree) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ finsuppAntidiagIffDegree ∈ G.support, AbcStatement.ht (G.coeff finsuppAntidiagIffDegree) ≤ ∑ supportFinrank ∈ G.support, H := Finset.sum_le_sum fun finsuppAntidiagIffDegree _ => hH finsuppAntidiagIffDegree
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast supportLeTotalDegree G hδ
  have hS0 : 0 ≤ ∑ finsuppAntidiagIffDegree ∈ G.support, AbcStatement.ht (G.coeff finsuppAntidiagIffDegree) := Finset.sum_nonneg fun finsuppAntidiagIffDegree _ => valueNonneg_18 _
  have hL : 0 ≤ L := by rw [hLdef]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ finsuppAntidiagIffDegree ∈ G.support, MvPolynomial.monomial finsuppAntidiagIffDegree (y finsuppAntidiagIffDegree)
  have hcoeff : ∀ finsuppAntidiagIffDegree, G₀.coeff finsuppAntidiagIffDegree = if finsuppAntidiagIffDegree ∈ G.support then y finsuppAntidiagIffDegree else 0 := fun finsuppAntidiagIffDegree => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hmapImpl : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext finsuppAntidiagIffDegree
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy finsuppAntidiagIffDegree hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have hLogIdentity_227 : ∀ finsuppAntidiagIffDegree, Real.log (max 1 (house ((G₀.coeff finsuppAntidiagIffDegree : 𝓞 K) : K))) ≤ L := fun finsuppAntidiagIffDegree => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy finsuppAntidiagIffDegree hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, detIdentity_104, hg, hsmoothInProof, hpts⟩ :=
    PlaneModel.abcStatementIdentity_3 δ K i G H hδ hG hH G₀ m hm hmapImpl L hL hLogIdentity_227
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + cfInProof_2 K) := by
    have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + cfInProof_2 K := by linarith
    have hL1Impl : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + cfInProof_2 K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * cfInProof_2 K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * cfInProof_2 K := by nlinarith
      rw [hLdef]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have expInProof_148 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + cfInProof_2 K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + cfInProof_2 K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + cfInProof_2 K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + cfInProof_2 K) := by ring
  push_cast at hsize
  have hgen' : (negLeNegTransLt hsize M).FilterCondition i C y' := hgen
  exact ⟨negLeNegTransLt hsize M, Ω, ‹_›, ‹_›, C, y', g, hgen', detIdentity_104, hg, hsmoothInProof, hpts⟩

end Arithmetic.AllDegreesForm
