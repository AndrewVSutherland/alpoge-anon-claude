module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem spanIdentity_36 (F : E.LocalLogConditionRLeTopLeData) {k kkImpl : ℕ} (hk : k < F.r) (hkkImpl : kkImpl = k ∨ kkImpl = k + 1) :
    normLeBoundedContinuousFunction F kkImpl = boxSum Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.fractionRingAlgebraMap (F.e (aIdentity k F.S.r α)) (F.S.N (aIdentity k F.S.r α)) (eisensteinSeriesUpperHalfPlane F kkImpl (aIdentity k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have hValueEqZero_15 : k < F.S.r := by omega
  have hMon_3 : kkImpl ≤ F.S.r := by rcases hkkImpl with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.fractionRingAlgebraMap (F.e n) (F.S.N n) (eisensteinSeriesUpperHalfPlane F kkImpl n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin kkImpl ⊕ Fin (F.S.r + 1 - kkImpl) → ℕ := fun α =>
    Sum.elim (fun i : Fin kkImpl => (i : ℕ)) (fun i : Fin (F.S.r + 1 - kkImpl) => kkImpl + (i : ℕ)) α
  let Γ : Fin kkImpl ⊕ Fin (F.S.r + 1 - kkImpl) → Type := fun α => expIdentity E.w.D (F.S.N (idx α))
  let Z : ∀ α, MixedSampleSpace → Γ α := fun α => eisensteinSeriesUpperHalfPlane F kkImpl (idx α)
  have hU := F.X.matrixZModZModGt kkImpl hMon_3
  have h1 := ExportDependsOnTheory.submoduleIndep hU (Equiv.prodAssoc _ _ _).symm
  have h2 := ExportDependsOnTheory.submoduleSubmoduleHA h1
  have hZImpl : IsUniformLocal fun ω α => Z α ω := by
    have h3 := ExportDependsOnTheory.submoduleIndep h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < kkImpl := i.isLt
      show eisensteinSeriesUpperHalfPlane F kkImpl (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [eisensteinSeriesUpperHalfPlane, hi]
    · have hi : ¬ kkImpl + (i : ℕ) < kkImpl := by omega
      show eisensteinSeriesUpperHalfPlane F kkImpl (kkImpl + (i : ℕ)) ω = F.X.X (kkImpl + (i : ℕ)) ω
      simp [eisensteinSeriesUpperHalfPlane, hi]
  obtain ⟨hZu, hAlgebraicIndependentGt⟩ := iffCardSubmoduleIndep.mp hZImpl
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show kkImpl + (i : ℕ) ≤ F.S.r; omega
  have hptImpl : ∀ α, IsPolarToInvariants (g (idx α)) ∧ IsFixedByStabilizer (Z α) (g (idx α)) := by
    intro α
    have ht : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, E.g, E.logBound, E.hMulLeB, subringInProof_47 F (idx α)⟩
    have ha : ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.topInProof_2 (Z α) ht ha (hZu α), E.ℛ.fix (Z α) ht ha (hZu α)⟩
  have : E.w.W.IsDense := E.w.toExt.isDense
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hAlgebraicIndependentGt hptImpl
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < kkImpl
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = kkImpl + j := ⟨n - kkImpl, by omega⟩
      have hj' : j < F.S.r + 1 - kkImpl := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), SupportSingleSubsetIsDenseTheory.FixCondition t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → boxSum s (fun i => u (e i)) = boxSum (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : SupportSingleSubsetIsDenseTheory.FixCondition (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have heImpl : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have hSingleIdentityDivisibility : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj hjaImpl
        exact ha ((he j (by simp [hj]) a (by simp) hjaImpl) ▸ hj)
      rw [hF'.insertUpdate ha, Finset.image_insert, (hF _).insertUpdate hSingleIdentityDivisibility, ih heImpl]
  have hL : normLeBoundedContinuousFunction F kkImpl = boxSum Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have hUnivIdentity_30 : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.fractionRingAlgebraMap (F.e F.S.r) (F.S.N F.S.r) (eisensteinSeriesUpperHalfPlane F kkImpl F.S.r) = 0
    rw [valueEqZero_328 F (by omega)]
    exact E.ℛ.zero _ _
  have hdrop : boxSum Finset.univ u = boxSum (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, xIdentity]
  let specInProof_19 : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨aIdentity k F.S.r α, by have := aIdentityLeCard F hk α; omega⟩
  have hInjectiveEqEquivFin : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      specInProof_19 a = specInProof_19 b → a = b := by
    intro a _ b _ hab
    have h : aIdentity k F.S.r a = aIdentity k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [aIdentity] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have hUnivIdentity_29 : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image specInProof_19 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [specInProof_19, aIdentity, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [specInProof_19, aIdentity, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [specInProof_19, aIdentity]; omega)⟩
  show normLeBoundedContinuousFunction F kkImpl = boxSum Finset.univ fun α => u (specInProof_19 α)
  rw [hcomp specInProof_19 Finset.univ hInjectiveEqEquivFin, hUnivIdentity_29, hL, hcomp Fin.castSucc Finset.univ hcs, hUnivIdentity_30, ← hdrop]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
