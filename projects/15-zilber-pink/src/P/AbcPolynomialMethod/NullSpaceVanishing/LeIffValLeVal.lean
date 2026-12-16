import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldCardCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Hcong
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
variable [CardNatAbsCondition]

namespace CardPrimeCondition_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem subfieldValues [Fintype ι] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s) (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z F := by
  unfold supIdentity ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesInProof, Pt.valuationBound_3, elimTraceEnd_2, elimInrSubgroup, subgroupInProof_11]

theorem valuesInProof_3 [Fintype ι] [Fintype κ] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ subgroupInProof_10 κ i, valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupInProof_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [elimTraceEnd_2, hl, le_trans hl hij]
    · rfl
  simp only [valuesInProof, Pt.valuationBound_3, key]

theorem sizePos (k : ℕ) : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)

end CardPrimeCondition_5

open CardPrimeCondition_5 in
theorem leIffValLeVal : CardPrimeCondition_5 := by
  intro h1 lamInProof_79 hloc h2 h9Impl h10Impl ι κ _ _ n s k hι hκ hn0Impl hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ hp hN hPowBound_4
    hdpImpl hMatrixBound hOneBound_44 elimSym_2 F hF
  by_contra hNeInProof
  obtain ⟨i, hi, G, hG, hG0Impl⟩ := nullNeSubfield p _ τ γ _ z s F hF hNeInProof
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountIdentity := hAddLeL.count
  have hLeIffValLeVal_2 := oneStrictBound_12 k s hk hsk
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardNatAbsCondition.sz k := by
    have := CardNatAbsCondition.factorialBound k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (sizePos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set eisensteinSeriesUpperHalfPlane := valuesInProof (s := s) (k := k) n z ρ pl with hyv
  have hLeIffValLeVal := h9Impl ι κ n s k hι hκ hn0Impl hnk hAddLeL p z ρ pl g τ γ x N elimSym_2 (fun c => (hρ c).1) hp hN hPowBound_4
    i' (fun _ => G) (fun _ => hG)
  have logHeightLeFinrank : ev (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (∏ _a : Fin (maxInProof_6 k s (i' + 1) N), supIdentity (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, subfieldValues z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Impl
  have hE := lamInProof_79 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (.inr (.inl L)) (intermediateFieldInProof_2 k s) (subgroupElim κ n x i')
    (∏ _a : Fin (maxInProof_6 k s (i' + 1) N), supIdentity (κ := κ) (φ := Unit) (s := s) p n G) logHeightLeFinrank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmoduleDep p _ (subgroupInProof_10 (ι := ι) (φ := Unit) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (submoduleInProof_6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldInProof_2 k s)) :
      submoduleInProof_6 (IhCases (subgroupInProof ι κ Unit s) (elimInProof_6 ι s (traceEnd ι n s k)))) = submoduleSubgroup_2 κ n L := by
    simp only [submoduleSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Impl h1 hloc h2 ι κ n s k hι hκ hn0Impl hnk hAddLeL p z ρ pl x N dp dq hρ hp hN hPowBound_4
    hdpImpl hMatrixBound hOneBound_44 i'
  have hMem_22 : submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n i') ≤ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n L) := by
    have hsub : subgroupInProof_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupInProof_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupInProof_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hc := hloc p (subgroupInProof_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupInProof_10 (ι := ι) (φ := Unit) κ i') (subgroupInProof_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldInProof_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesInProof_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapImpl := h1 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n L) (submoduleSubgroup_2 κ n i') (subgroupElim κ n x i')
  have hzeroImpl := hcomapImpl.2.2.2.2.1 hMem_22
  have htriImpl := hcomapImpl.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (elimInr (subgroupInProof_11 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (K := ResidueGeometry.PrimeFieldClosure p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupInProof_11 ι κ Unit n s) hNpos
  have hlowImpl : (intermediateFieldInProof_2 k s / 2) ^ Fintype.card (elimInr (subgroupInProof_11 ι κ Unit n s)) ≤
      (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 (intermediateFieldInProof_2 k s * N)) : ℝ) /
        Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bInProof_3 : arithmeticConstantTuple k s (i' : ℕ) / (CardNatAbsCondition.sz k : ℝ) ≤ arithmeticConstantTuple k s s / (CardNatAbsCondition.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith

end Arithmetic.ConstantTuple.RuleSystem.Over
