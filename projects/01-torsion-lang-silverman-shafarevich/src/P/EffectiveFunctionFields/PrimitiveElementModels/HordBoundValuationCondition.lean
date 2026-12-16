module
public import P.EffectiveFunctionFields.PrimitiveElementModels.XMemO
public import P.EffectiveFunctionFields.PrimitiveElementModels.GenSubalgebraCondition

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm MinimalPrimTheory

attribute [local instance] ModelInProof.mvPolynomialDim ModelInProof.fractionRingMvPolynomial_3

theorem hordBoundValuationCondition : ArithmeticCondition_95 := by
  intro seqInProof hCS G G' hJImpl hS coeApply hordBound E g ι _ w hw
  have hG : ValuationCondition G := hJImpl.1
  have hA : SizeCalculus.AlgOfSizeNatAbsCondition G := hS.1.1
  have hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hS.1.2.1
  have hQ : SizeCalculus.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := coeApply E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have hPowEqLeTrans_2 : 1000 ≤ G^[2] g := hG.powBoundInProof_7 g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.add_memInProof (hG.add_memInProof h1 h1) (le_trans (by norm_num) hPowEqLeTrans_2 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have h8Impl : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.mulLeMax h1 h1
    exact hG.mulLeMax (le_trans (by norm_num) hPowEqLeTrans_2 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have hdegImpl : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.powBoundInProof_4 h2) (by norm_num)
  have hdisc : ∀ k, Bounded (G^[k] (G^[6] g)) M.metricStrictBound := fun k =>
    boundedDegree_8 ((hG.up h8Impl (by norm_num)).trans (hG.bLePow k _)) M.boundedDegree_40
  have hAdjoinMembership_3 : map (algebraMap ℤ ℚ) M.metricStrictBound ≠ 0 := fun h =>
    M.aevalNeZero_3 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have hstepImpl : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.GenSubalgebraCondition (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = multipliersInProof (arithmeticInProof_64 O (map (algebraMap ℤ ℚ) M.metricStrictBound)) →
      M.GenSubalgebraCondition (G^[k + 1] (G^[6] g)) O' := fun k O O' hP hSubalgebraEqSubmodule hO' => by
    rw [Function.iterate_succ_apply']; exact M.subringToSubring G hordBound (hdisc k) hP hSubalgebraEqSubmodule hO'
  have hchain : ∃ j ≤ M.powerBasisFractionRing.dim * (map (algebraMap ℤ ℚ) M.metricStrictBound).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.GenSubalgebraCondition (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    xMemO_6 seqInProof hCS G M.GenSubalgebraCondition (G^[6] g) M.powerBasisFractionRing.dim M.powerBasisFractionRing.basis
      (map (algebraMap ℤ ℚ) M.metricStrictBound) M.order M.injectiveAlgebraMap_2 M.linearIndependentMvPolynomial M.subalgebraEqSubmodule hAdjoinMembership_3
      (fun _ hx => M.algebraMapMemOrder hx) M.subalgebraToSubmodule_2 (M.orderInProof_23 G hR hdim hdegImpl hsize) hstepImpl
  obtain ⟨j, hj, O, ⟨z, hz, hfam⟩, -, hfg, hallImpl⟩ := hchain
  have hjle : j + 8 ≤ G^[99] g := by
    have hSubfieldIdentity_4 : (map (algebraMap ℤ ℚ) M.metricStrictBound).totalDegree ≤ 8 * G g ^ 2 := M.algebraMapLePow_6
    have hpd : M.powerBasisFractionRing.dim ≤ G g := by rw [M.dimEqMinimal]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd hSubfieldIdentity_4)
    have hprodImpl : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.mulLeMax (hG.up h1 (by norm_num)) h8Impl
    have hPowEqOnePow : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) hPowEqLeTrans_2 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.add_memInProof (hj'.trans hprodImpl) hPowEqOnePow).trans (hG.powLeSize (by norm_num) le_rfl)
  have hfinalImpl : G^[j + 8] g ≤ G' g := by
    have := hJImpl.2 g
    rw [Function.iterate_one] at this
    exact (hG.powLeSize hjle le_rfl).trans this
  have hmjImpl : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have liftInProof_38 : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [hmjImpl, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have hPowEqBy_754 : G^[j] (G^[6] g) ≤ G' g := by
    rw [hmjImpl]; exact (hG.powLeSize (by omega) le_rfl).trans hfinalImpl
  have hmpos : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.valuationStrictBound_2 g)) ((hG.up h1 (by norm_num)).trans (hG.bLePow j _))
  have hgleImpl : g ≤ G^[j] (G^[6] g) := (hG.bLePow 6 g).trans (hG.bLePow j _)
  let valuationSubringValuation : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ hmpos⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have heightLeFinrank : ∀ k, AlgOfSize (G' g) E.y (z k : E.K) := fun k => by
    have hContinuousIdentity : M.dimOfDigitsFin.FamImpl (G^[j] (G^[6] g)) w := ⟨hfam.1, hw.2.1.trans hgleImpl, fun l => algOfSize_4
      ((hG.powBoundInProof_32 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.bLePow j _)))
      (M.algOfSizeOfDigitsFin G hA hG l)⟩
    have hq := hQ M.dimOfDigitsFin _ ι w (z k : E.K) hContinuousIdentity (hfam.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => algOfSize_4 (hgleImpl.trans (hG.valuationStrictBound_2 _).le) (hw.2.2 l)) hq
    rw [liftInProof_38] at hr
    exact algOfSize_4 hfinalImpl hr
  refine ⟨valuationSubringValuation, ⟨hw.1.trans (hgleImpl.trans hPowEqBy_754), (Fintype.card_fin _).le, fun i => heightLeFinrank _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.isIntegralInProof_80 (M.isIntegralOfDigitsFin_2 (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have hxO : xl ∈ Subalgebra.toSubmodule O := hallImpl xl (M.isIntegralMvPolynomial_2 (M.isIntegralOfDigitsFin hx))
    rw [hz] at hxO
    have hSubmoduleEqBy_32 : x ∈ (Submodule.span (subalgebraInProof_16 M.ofDigitsFin) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.submoduleEqSubtype z]; exact ⟨xl, hxO, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hSubmoduleEqBy_32
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 hPowEqBy_754
    have hzf : valuationSubringValuation ⟨k, hk⟩ = (z k : E.K) := by simp only [valuationSubringValuation, Nat.mod_eq_of_lt k.2]
    have hsmulImpl : c k • (z k : E.K) = (Subalgebra.inclusion M.ofDigitsFinBound (c k)) • valuationSubringValuation ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [hsmulImpl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Arithmetic.EffectiveAlgebra
