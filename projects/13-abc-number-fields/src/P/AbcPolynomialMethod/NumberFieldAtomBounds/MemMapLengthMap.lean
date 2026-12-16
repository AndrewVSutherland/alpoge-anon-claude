import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldCardCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Hcong
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
import P.AbcPolynomialMethod.NullSpaceVanishing.OneLePow
import P.AbcPolynomialMethod.NumberFieldAtomBounds.SubmoduleSubfield
import P.AbcPolynomialMethod.NumberFieldAtomBounds.LenX

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
variable [CardNatAbsCondition]

namespace CardPrimeCondition_5
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem subfieldValues [Fintype ι] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s) (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n F) = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z F := by
  unfold supIdentity ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [valuesInProof, Pt.valuationBound_3, elimTraceEnd_2, elimInrSubgroup, subgroupInProof_11]

theorem valuesInProof_3 [Fintype ι] [Fintype κ] (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i j : Fin s)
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

theorem sizePos (k : ℕ) : (0 : ℝ) < CardNatAbsCondition.sz k := by
  exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)

end CardPrimeCondition_5

open CardPrimeCondition_5 in
theorem leIffValLeVal : CardPrimeCondition_5 := by
  intro h1 lamInProof_79 hloc h2 h9Impl h10Impl ι κ _ _ n s k hι hκ hn0Impl hnk hAddLeL p _ z ρ pl g τ γ x N dp dq hρ
      hp hN hPowBound_4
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
  have hMem_22 : submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n i') ≤
      submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n L) := by
    have hsub : subgroupInProof_10 (ι := ι) (φ := Unit) κ i' ⊆ subgroupInProof_10 (ι := ι) (φ := Unit) κ L := by
      rw [show subgroupInProof_10 (ι := ι) (φ := Unit) κ L = Finset.univ from univMemFilter hs]; exact
          Finset.subset_univ _
    have hc := hloc p (subgroupInProof_11 ι κ Unit n s) (eisensteinSeriesUpperHalfPlane (.inr (.inl i'))) (eisensteinSeriesUpperHalfPlane (.inr (.inl L)))
      (subgroupInProof_10 (ι := ι) (φ := Unit) κ i') (subgroupInProof_10 (ι := ι) (φ := Unit) κ L) (intermediateFieldInProof_2 k s * N)
      (fun l hl j _ => by rw [hyv, valuesInProof_3 z ρ pl i' L hiL l hl]) hsub
    exact Submodule.comap_mono hc
  have hcomapImpl := h1 p (subgroupInProof_11 ι κ Unit n s) N eisensteinSeriesUpperHalfPlane (submoduleSubgroup_2 κ n L) (submoduleSubgroup_2 κ n i') (subgroupElim κ n x i')
  have hzeroImpl := hcomapImpl.2.2.2.2.1 hMem_22
  have htriImpl := hcomapImpl.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (elimInr (subgroupInProof_11 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (K := ResidueGeometry.PrimeFieldClosure p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupInProof_11 ι κ Unit n s) hNpos
  have hlowImpl : (intermediateFieldInProof_2 k s / 2) ^ Fintype.card (elimInr (subgroupInProof_11 ι κ Unit n s)) ≤
      (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1
          (intermediateFieldInProof_2 k s * N)) : ℝ) /
        Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bInProof_3 : arithmeticConstantTuple k s (i' : ℕ) / (CardNatAbsCondition.sz k : ℝ) ≤ arithmeticConstantTuple k s s / (CardNatAbsCondition.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (sizePos k).le
  linarith

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
  DivLeDivOfNonnegLeftHQTheory modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
variable [CardNatAbsCondition]

namespace NumberFieldCardCondition_5

variable {F : Type} [Field F] [NumberField F]

theorem arithmeticEqLog (a : ℤ) : varLocalHeight (a : 𝓞 F) = intLogHeight a := by
  unfold varLocalHeight intLogHeight
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, valueEqZero_128]

theorem logBound_133 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    varLocalHeight (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : varLocalHeight (a : 𝓞 F) = intLogHeight (a : ℤ) := by rw [← arithmeticEqLog (F := F), Int.cast_natCast]
  rw [e]; exact logBound_44 k h

theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJImpl : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end NumberFieldCardCondition_5

open NumberFieldCardCondition_5 in
theorem cardConstantSizeC : NumberFieldCardCondition_5 := by
  intro mulNegOfNegOfPos F _ _ ι κ _ _ n s k c1 c2 c3Impl ofNatCond hAddLeL Q J pl w g τ γ M q y e ρ x hJImpl hτ hw hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivIdentity, hL⟩ := valueEqZero_23 hAddLeL hk
  have hIdealEqPosOfNeZero : (0:ℝ) < CardNatAbsCondition.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ J := by exact_mod_cast hJImpl
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (CardNatAbsCondition.sz k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Impl : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ 2 / (CardNatAbsCondition.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (CardNatAbsCondition.sz k : ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * CardNatAbsCondition.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := CardNatAbsCondition.factorialBound k; omega)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inlInProof_57 m]
  have htT : ∀ l, 1 / (CardNatAbsCondition.sz k : ℝ) ≤ (subgroupInProof_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (traceEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBImpl (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have heightLeFinrank : ∀ l, (Q:ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Impl (hyeImpl l).2
  have hz0Impl : ∀ l : subgroupInProof ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((subgroupInProof_14 (κ := κ) x l : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Impl
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * varLocalHeight a ≤ J → (Q:ℝ) * (varLocalHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hNormStrictBound : (Q:ℝ) * varLocalHeight (0 : 𝓞 F) ≤ J := by rw [valueEqZero_33, mul_zero]; exact hJ0Impl
  have hnatImpl : ∀ a : ℕ, a ≤ gBImpl (Fintype.card ι) n k s → (Q:ℝ) * varLocalHeight (a : 𝓞 F) ≤ J := fun a ha =>
    intermediateFieldBound hAevalGtElim (logBound_133 k ha) hL hOneDivIdentity hIdealEqPosOfNeZero hJ'
  have hplImpl : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyeImpl (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0Impl
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((subgroupInProof_14 (κ := κ) x l : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J ∧
      (Q : ℝ) * (varLocalHeight (elimTraceEnd (s := s) (k := k) n y ρ pl v l) -
        ((elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hasDerivAtGtAeval hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨arrIdentity NNReal.coe_one hJ0Impl (hplImpl j) hHQQ_5, heightLeFinrank (pl j)⟩
    · by_cases hji : j ≤ i
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have logHeightLeFinrank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨hasDerivAtGtAeval hJ0Impl (hyeImpl m).1 (hA2 m).1 he1, heightLeFinrank m⟩
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have logHeightLeFinrank : elimTraceEnd_3 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvImpl, logHeightLeFinrank]; exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp m))⟩
    · exact ⟨hz0Impl _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos F ι k _ (gBImpl (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivIdentity hJ')⟩
    · exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ (hnatImpl _ (hgp gp m))⟩
      · have hvImpl : elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hvImpl]; exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
    · exact ⟨hz0Impl _, hs0 _ hNormStrictBound⟩
  · intro v hvImpl
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvImpl i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupInProof_25 κ x i l = subgroupInProof_14 (κ := κ) x l ∨
      (subgroupInProof_25 κ x i l = 0 ∧ elimTraceEnd (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupInProof_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupInProof_10, h])
        exact ite_eq_right hji
      · exact absurd (by simp [subgroupInProof_10]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * normFinrank (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (CardNatAbsCondition.sz k : ℝ)) * J
    obtain ⟨-, hWMemM, hwJ⟩ := hw i i.2
    rw [hQQ_2 i i.2]
    exact ⟨hWMemM, mulBoundInProof_16 NNReal.coe_one hJ0Impl hwJ hHQQ_5⟩

theorem memMapLengthMap : RulesConditionSubgroupElimCondition := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end
