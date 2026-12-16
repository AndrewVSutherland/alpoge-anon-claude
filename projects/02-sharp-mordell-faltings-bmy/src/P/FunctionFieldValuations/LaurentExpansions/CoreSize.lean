import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.UltraproductFunctionFields.UltrafilterFunctionField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module IntermediateField Filter
open SmoothCurve SmoothCurve.NodalFamilyLemmas SubringMapsCondition

namespace NegPartNegFinrankDvdOfLeLeftTheory

section
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

theorem transcendentalEqAdd (h : ExpSymSubmoduleValuationSubringData) (n : ℕ) (hn : 2 * genusImpl K L ≤ n) :
    ∃ x : L, Transcendental K x ∧ finrank K⟮x⟯ L = n + 1 := by
  classical
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := K) (F := L)
  obtain ⟨P, -⟩ := existsHeightOneSpectrumAsIdeal ht 0
  have a := (h K L).1 (Finsupp.single P (n : ℤ)) (by rw [Finsupp.degree_single]; omega)
  have b := (h K L).1 (Finsupp.single P (n + 1 : ℤ)) (by rw [Finsupp.degree_single]; omega)
  rw [Finsupp.degree_single] at a b
  have le : pImpl (Finsupp.single P (n : ℤ)) ≤ pImpl (Finsupp.single P (n + 1 : ℤ)) :=
    withZeroExpLeExpLe (Finsupp.single_le_single.2 (by omega))
  obtain ⟨x, x1, x2Impl⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => by
    rw [canonicalHeights_2, ← e, ← canonicalHeights_2] at b
    omega)
  have x0 : x ≠ 0 := fun e => x2Impl (e ▸ zero_mem _)
  rw [valuationIdentityIff_3 x0] at x1 x2Impl
  have off : ∀ Q ≠ P, 0 ≤ Q.valuationIdentity x := fun Q q => by simpa [Finsupp.single_eq_of_ne q] using x1 Q
  have o : P.valuationIdentity x = -(n + 1) := by
    have := x1 P
    rw [Finsupp.single_eq_same] at this
    by_contra c
    refine x2Impl fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same]; omega
    · simpa [Finsupp.single_eq_of_ne q] using off Q q
  have tr : Transcendental K x := transcendentalIffRange.2 fun ⟨c, e⟩ => by
    rw [← e, P.algebraMapEqZero] at o
    omega
  have e : (natDegreeBound K x)⁻ = Finsupp.single P (n + 1 : ℤ) := Finsupp.ext fun Q => by
    change (natDegreeBound K x Q)⁻ = _
    rw [valuationIdentityIdentity_3]
    rcases eq_or_ne Q P with rfl | q
    · rw [Finsupp.single_eq_same, o, negPart_neg, posPart_eq_self.2 (by omega)]
    · rw [Finsupp.single_eq_of_ne q, negPart_eq_zero.2 (off Q q)]
  have := degreeEqFinrank tr
  rw [e, Finsupp.degree_single] at this
  exact ⟨x, tr, by omega⟩

theorem appIdentity_2 (h : ExpSymSubmoduleValuationSubringData) : ∃ x y : L, Transcendental K x ∧ finrank K⟮x⟯ L ≤ 2 * genusImpl K L + 2 ∧
    (natDegreeBound K y)⁻.degree ≤ (2 * genusImpl K L + 2 : ℕ) ∧ K⟮x, y⟯ = ⊤ := by
  obtain ⟨x, x1, x2Impl⟩ := transcendentalEqAdd (K := K) (L := L) h _ le_rfl
  obtain ⟨y, y1Impl, y2⟩ := transcendentalEqAdd (K := K) (L := L) h _ (Nat.le_succ _)
  refine ⟨x, y, x1, by omega, by rw [degreeEqFinrank y1Impl, y2], finrank_eq_one_iff_eq_top.1 ?_⟩
  have a := finrank_dvd_of_le_left (adjoin.mono K {x} {x, y} (by simp))
  have b := finrank_dvd_of_le_left (adjoin.mono K {y} {x, y} (by simp))
  rw [x2Impl] at a
  rw [y2] at b
  exact Nat.dvd_one.1 ((Nat.dvd_add_right a).1 b)

end

theorem submoduleRestrictScalars {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} (tr : Transcendental K x)
    (F : IntermediateField K⟮x⟯ Ω) [FiniteDimensional K⟮x⟯ F] : submoduleInProof_4 K (F.restrictScalars K) := by
  let L : IntermediateField K Ω := F.restrictScalars K
  let t : L := ⟨x, F.algebraMap_mem (AdjoinSimple.gen K x)⟩
  have tt : Transcendental K t := (transcendental_algebraMap_iff (algebraMap L Ω).injective).1 tr
  have e0 : K⟮t⟯.map L.val = K⟮x⟯ := by rw [adjoin_map]; simp [t]
  exact ⟨t, tt, Module.Finite.of_equiv_equiv (A₁ := K⟮x⟯) (B₁ := F)
    ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).symm.toRingEquiv (RingEquiv.refl _) (by
      ext a
      obtain ⟨a, rfl⟩ := ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).surjective a
      exact congrArg (fun z : K⟮t⟯ => ((z : L) : Ω)) (AlgEquiv.symm_apply_apply _ a))⟩

end NegPartNegFinrankDvdOfLeLeftTheory

open NegPartNegFinrankDvdOfLeLeftTheory in
theorem coreSize (h : ValuationSubringData_25) : LaurentExpansions.Core := by
  classical
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g hg
  choose x y x1 x2Impl y1Impl top using fun k => appIdentity_2 (K := E k) (L := L k) h.matrixNeZero
  simp only [hg] at x2Impl y1Impl
  have tr := (locInProof_2.restrictInProof_58 𝒰 E L K Ω e ℓ he hl hψ x x1).1
  have alg : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (natDegreeBound (E k) (w k))⁻.degree ≤ n) → IsAlgebraic K⟮ℓ x⟯ (ℓ w) := by
    intro n w hw
    by_cases ev : ∀ᶠ k in 𝒰, w k ∈ Set.range (algebraMap (E k) (L k))
    · have : ∀ k, ∃ a, w k ∈ Set.range (algebraMap (E k) (L k)) → algebraMap (E k) (L k) a = w k := fun k => by
        by_cases c : w k ∈ Set.range (algebraMap (E k) (L k))
        · exact c.imp fun _ a _ => a
        · exact ⟨0, fun c' => (c c').elim⟩
      choose a ha using this
      rw [← (FunctionFieldEqInvOfMulEqOneRightTheory.valuationIff_9 hl).2 (ev.mono ha), ← hψ]
      exact (isAlgebraic_algebraMap _).tower_top _
    rw [← Ultrafilter.eventually_not] at ev
    let N := max n (2 * g + 2)
    have : ∀ k, ∃ G : MvPolynomial (Fin 2) (E k), (G ≠ 0 ∧ G.totalDegree ≤ 2 * N) ∧ ((∀ j,
        Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N) → MvPolynomial.aeval (fun j => ![x, w] j k) G = 0) := fun k => by
      by_cases c : ∀ j, Transcendental (E k) (![x, w] j k) ∧ FiniteDimensional (E k)⟮![x, w] j k⟯ (L k) ∧
        finrank (E k)⟮![x, w] j k⟯ (L k) ≤ N
      · obtain ⟨G, a1, a2, a3⟩ := locInProof_2.restrictInProof_26 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, a4Impl⟩ := locInProof_2.restrictInProof_23 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((locInProof_2.restrictInProof_14 K Ω 0 (fun i => ℓ (![x, w] i)) G').2 0 tr).1 a1 ((a4Impl _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, hw] with k a b
    have t := transcendentalIffRange.2 a
    rw [degreeEqFinrank t, Nat.cast_le] at b
    exact g2 k (Fin.forall_fin_two.2 ⟨⟨x1 k, finiteDimensionalInProof (x1 k), (x2Impl k).trans (le_max_right _ _)⟩, t, finiteDimensionalInProof t,
      b.trans (le_max_left _ _)⟩)
  have ay := alg _ y (.of_forall y1Impl)
  let F : IntermediateField K⟮ℓ x⟯ Ω := K⟮ℓ x⟯⟮ℓ y⟯
  have fin : FiniteDimensional K⟮ℓ x⟯ F := adjoin.finiteDimensional ay.isIntegral
  have hx : ℓ x ∈ F.restrictScalars K := F.algebraMap_mem (AdjoinSimple.gen K (ℓ x))
  have cl : ∀ z, IsAlgebraic K⟮ℓ x⟯ z → z ∈ F.restrictScalars K := fun z hz => by
    refine (sup_le (adjoin_simple_le_iff.2 hx) (adjoin_le_iff.2 (Set.range_subset_iff.2 ?_)) : _ ≤ F.restrictScalars K)
      (locInProof_2.restrictInProof_116 𝒰 E L K Ω e ℓ he hl hψ x (2 * g + 2) 2 ![x, y]
        (fun k => ⟨x1 k, finiteDimensionalInProof (x1 k), x2Impl k, top_le_iff.1 ((top k).ge.trans (adjoin.mono _ _ _ ?_))⟩)
        (Fin.forall_fin_two.2 ⟨isAlgebraic_algebraMap (AdjoinSimple.gen K (ℓ x)), ay⟩) z hz)
    · exact Fin.forall_fin_two.2 ⟨hx, mem_adjoin_simple_self K⟮ℓ x⟯ (ℓ y)⟩
    · exact Set.pair_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  exact ⟨F.restrictScalars K, submoduleRestrictScalars tr F, fun z hz => cl z ((show IsAlgebraic F z from hz).restrictScalars _),
    fun n w hw => cl _ (alg n w hw)⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
