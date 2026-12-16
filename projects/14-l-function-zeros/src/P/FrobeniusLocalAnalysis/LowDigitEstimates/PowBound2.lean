module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.Bound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.IsEmptyElimSubmodule
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSwap
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ScalarColumnImage

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_763 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (n Q : ℕ) [NeZero Q], UltrafilterTendstoTendstoCharZero E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) →
      IntegralIdentityLogCondition E.w E.sc m Q → IntegralIdentityLogCondition E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, MixedSampleSpace → expIdentity E.w.D Q), Fintype.card ι = n →
        E.LocalResolutionDataCondition X → E.matrixPolynomialIdentity F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := powBoundInProof_672 hH κ k
  obtain ⟨matrixInProof_11, hR⟩ := powBoundInProof_767 hH κ k
  obtain ⟨continuousGtFderiv, hD⟩ := zModIdentity_15 hH κ k
  obtain ⟨cS, hS⟩ := ArtinLSeries.LocalResolutionData.swap hH κ k
  obtain ⟨cBImpl, hB⟩ := bound hH κ
  refine ⟨max (max isAdicCompleteIdeal_2 matrixInProof_11) (max (max continuousGtFderiv cS) cBImpl), fun E hE => ?_⟩
  have hEAImpl : E.SubringLamCondition isAdicCompleteIdeal_2 := ArtinLSeries.LocalResolutionData.SubringLamCondition.mono (le_trans (le_max_left isAdicCompleteIdeal_2 matrixInProof_11) (le_max_left _ _)) hE
  have hAlgebraMapMembership : E.SubringLamCondition matrixInProof_11 := ArtinLSeries.LocalResolutionData.SubringLamCondition.mono (le_trans (le_max_right isAdicCompleteIdeal_2 matrixInProof_11) (le_max_left _ _)) hE
  have hWittVectorGt : E.SubringLamCondition continuousGtFderiv :=
    ArtinLSeries.LocalResolutionData.SubringLamCondition.mono (le_trans (le_trans (le_max_left continuousGtFderiv cS) (le_max_left _ cBImpl)) (le_max_right _ _)) hE
  have hESImpl : E.SubringLamCondition cS :=
    ArtinLSeries.LocalResolutionData.SubringLamCondition.mono (le_trans (le_trans (le_max_right continuousGtFderiv cS) (le_max_left _ cBImpl)) (le_max_right _ _)) hE
  have algebraMapInProof_155 : E.SubringLamCondition cBImpl := ArtinLSeries.LocalResolutionData.SubringLamCondition.mono (le_trans (le_max_right _ cBImpl) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ hSet hQ extInProof_25 hcardInProof_14 hcardInProof_15 aevalInProof_86 hcardInProof_16 hN ι _ _ X hcard hX
  obtain ⟨hm1, realInProof_34, hmn, hr3Impl, hcomapImpl, submoduleMatrix_8, sumCondition_5⟩ := id hSet
  have hValueNonneg : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.hZBound]) k)
  have hMemSum_2 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have hMultisetIdentity_3 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) M →
        primeAlgebraicNumbers E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => extInProof_25, fun _ => aevalInProof_86⟩
    rw [← hs]
    exact hMultisetIdentity_3 ν t z
  have hMultiset_2 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← hMemSum_2 ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have hMemSum_3 : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, MixedSampleSpace → expIdentity E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.LocalResolutionDataCondition Y ∧
      v = E.matrixPolynomialIdentity F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        isEmptyElimSubmodule E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := intermediateFieldEqAlgebraMap E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E algebraMapInProof_155 m r₁ r₂ F F' hSet
  have hBd : ∀ M, ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (hMultiset_2 ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B distCone ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v hvImpl => by
      obtain ⟨w, hw, hvw⟩ := h v hvImpl
      linarith [le_csSup (hBd B distCone) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have hMultisetArtinLSeries : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have haddImpl : ∀ M t, ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', fIdentity⟩ := intermediateFieldEqAlgebraMap E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have ecInProof_3 : (fun z => Y' (some z)) = Y := funext fIdentity
    subst ecInProof_3
    have h : E.matrixPolynomialIdentity F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.matrixPolynomialIdentity F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E hEAImpl m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (hMultiset_2 (Option ν) _ _ hs' hF) hSet (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have hrem : ∀ M t, ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (hMultisetArtinLSeries t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      submoduleIndepEquivGt_5 E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.matrixPolynomialIdentity F F' tt (fun _ => Q) Y ≤
        E.matrixPolynomialIdentity F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E hAlgebraMapMembership m r₁ r₂ F F' tt (fun _ => Q) Y x (hMultiset_2 ν tt _ hs hF) hSet (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have hOneBound_29 : E.Υ ≠ 0 := by
    unfold ArtinLSeries.LocalResolutionData.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.mBound))
  have hQ2Impl : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ hOneBound_29)
  have hswap : ∀ M i j, ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have distCone : ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have ha1Impl : i + 1 ≤ r₁ := ha.1
      have ha2Impl : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨ha1Impl, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, ha2Impl⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ distCone
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have hrestImpl : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [hrestImpl]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have hAevalIdentity_94 : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have hUpdateOfNeIdentity : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, hAevalIdentity_94]; exact hQ2Impl
      · rw [hUpdateOfNeIdentity z h]; exact NeZero.ne Q⟩
    have hPlNonneg := hPl ν tt _ hs hF
    have hAddIdentity_197 : ∀ z, E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, hAevalIdentity_94]; exact hcardInProof_14
      · rw [hUpdateOfNeIdentity z h]; exact extInProof_25
    have hMemSum_4 : ∀ z, IntegralIdentityLogCondition E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, hAevalIdentity_94]; exact hcardInProof_16
      · rw [hUpdateOfNeIdentity z h]; exact aevalInProof_86
    have hSqrtIdentity_18 : primeAlgebraicNumbers E m r₁ r₂ tt q₁ := ⟨hPlNonneg.1, hAddIdentity_197, hMemSum_4⟩
    have hAddIdentity_25 := hMultiset_2 ν tt _ hs hF
    obtain ⟨Y₁, hCoeffMemExpBound_2, h1⟩ := hD E hWittVectorGt m r₁ r₂ F F' tt (fun _ => Q) q₁ Y hAddIdentity_25 hSet hPlNonneg hSqrtIdentity_18 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E hESImpl m r₁ r₂ F F' tt x y i j Q q₁ Y₁ hAddIdentity_25 hm1 realInProof_34 hmn hr3Impl hcomapImpl submoduleMatrix_8 sumCondition_5 hxy hx.symm hy'
      hPlNonneg.1 hQ extInProof_25 hcardInProof_14 hcardInProof_15 hAevalIdentity_94 hUpdateOfNeIdentity hMemSum_4 hCoeffMemExpBound_2
    rw [← ht₂] at h2
    have hRangeEqInfinitePlace : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := hMemSum_3 ν tt x (i + 1, j)
      have e2 := hMemSum_3 ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have hSqrtEqSqrtLeSqrt_2 : primeAlgebraicNumbers E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ hRangeEqInfinitePlace distCone
    have hMemSum : primeAlgebraicNumbers E m r₁ r₂ t₂ q₁ := ⟨hSqrtEqSqrtLeSqrt_2.1, hAddIdentity_197, hMemSum_4⟩
    obtain ⟨Y₂, hPowBound_84, h3⟩ := hD E hWittVectorGt m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ hAddIdentity_25 hSet hMemSum hSqrtEqSqrtLeSqrt_2 hCoeffMemExpBound_2
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, hRangeEqInfinitePlace, hPowBound_84, rfl⟩, ?_⟩
    linarith
  have hConstantCoeffEqZero : φ 0 = 0 := sub_self _
  have hscImpl := ArtinLSeries.NsmulSingletonConsAddTheory.powBoundInProof_634 r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ hConstantCoeffEqZero haddImpl hrem hswap
  have hRangeEqSumNonneg : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : ArtinLSeries.NsmulSingletonConsAddTheory.SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← hRangeEqSumNonneg] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.matrixPolynomialIdentity F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, hRangeEqSumNonneg, hX, rfl⟩
  have hle := le_csSup (hBd _ hFn) hmem
  have h0le : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← hMemSum_2 ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [valueEqZero_472]
  have hSSupIdentity : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
