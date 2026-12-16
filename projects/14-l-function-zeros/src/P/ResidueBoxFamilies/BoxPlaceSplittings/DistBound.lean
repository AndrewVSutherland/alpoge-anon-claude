module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ArtinLSeries.BoxShearEstimates.BoxStTheory.LtEdivAddOneMulSelfEdivMulLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

section PartitionPath
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ Δ' : Type} [Fintype Γ]

theorem distIdentityMatrixConditionEq {β : MixedSampleSpace → Δ} (hβ : Loc β) {Z : MixedSampleSpace → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') :
    entropyFiltration w.A.toGaussianGeometry β ⊞₂ (y ⊞₂ y') = (entropyFiltration w.A.toGaussianGeometry β ⊞₂ y) ⊞₂ y' :=
  (distIdentity_3 h (matrixCondition hβ) (submoduleMatrix_3 hβ) hy hy').2

theorem foldrIdentity_25 {ι : Type} (P : ι → FamImpl w Γ) {B B' : MixedSampleSpace → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add aevalIff).Y B = ((l.map P).foldr add aevalIff).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, foldrIdentity_25 P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem nodupLeDist {ι : Type} {β : MixedSampleSpace → Δ} (hβ : Loc β) (P : ι → FamImpl w Γ) {B B' : MixedSampleSpace → Γ}
    (hB : IsUniformLocal B) (hB' : IsUniformLocal B') (indepInProof_46 : Indep β B) (indepInProof_56 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (entropyFiltration w.A.toGaussianGeometry β ⊞₂ ((l.map P).foldr add aevalIff).Y B)
          (entropyFiltration w.A.toGaussianGeometry β ⊞₂ ((l.map P).foldr add aevalIff).Y B') ≤
        dist (entropyFiltration w.A.toGaussianGeometry β ⊞₂ (P i₀).Y B) (entropyFiltration w.A.toGaussianGeometry β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (entropyFiltration w.A.toGaussianGeometry β ⊞₂ (0 : w.A.M.F)) (entropyFiltration w.A.toGaussianGeometry β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨hilImpl, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : FamImpl w Γ := (l.map P).foldr add aevalIff with hInsertNotMem
    show dist (entropyFiltration w.A.toGaussianGeometry β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (entropyFiltration w.A.toGaussianGeometry β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        foldrIdentity_25 P l fun j hj => hP j fun hji => hilImpl (hji ▸ hj)
      rw [distIdentityMatrixConditionEq hβ indepInProof_46 ((P i).fix B hB) (R.fix B hB),
        distIdentityMatrixConditionEq hβ indepInProof_56 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (distBound _ _ _ _) ?_
      simp
    · rw [boxMidIdentityEq ((P i).Y B), boxMidIdentityEq ((P i).Y B'),
        distIdentityMatrixConditionEq hβ indepInProof_46 (R.fix B hB) ((P i).fix B hB),
        distIdentityMatrixConditionEq hβ indepInProof_56 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (distBound _ _ _ _) ?_
      simpa using nodupLeDist hβ P hB hB' indepInProof_46 indepInProof_56 i₀ hP l hnd

end PartitionPath

section Frame
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)]

theorem distBound_206 (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (J' : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α)))
    (famZMod_32 : ∀ π, FamImpl w (ZMod (Q (e.lo π)))) {Δ : Type} {β : MixedSampleSpace → Δ} (hβ : Loc β) {B B' : MixedSampleSpace → Box (e.matrixInProof_10 a Q)}
    (hB : IsUniformLocal B) (hB' : IsUniformLocal B') (indepInProof_46 : Indep β B) (indepInProof_56 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (hMvPolynomialIdentity_70 : B' = fun o => mvPolynomialInProof_92 e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((famBox_6 e fixInProof_2 J' famZMod_32).Y B ⊞₂ entropyFiltration w.A.toGaussianGeometry β)
        ((famBox_6 e fixInProof_2 J' famZMod_32).Y B' ⊞₂ entropyFiltration w.A.toGaussianGeometry β) ≤
      dist ((J' (e.up π₀)).Y (mvPolynomialPolynomial_2 (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ entropyFiltration w.A.toGaussianGeometry β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) := by
  set F := entropyFiltration w.A.toGaussianGeometry β with finiteDimensionalInProof_43
  set P : Pl → FamImpl w (Box (e.matrixInProof_10 a Q)) := fun π => add (comapSubmodule (proj (e.up π)) (projInProof_2 _) (J' (e.up π)))
    (comapSubmodule (zMod_48 e a π) (zMod_44 e fixInProof_2 π) (famZMod_32 π)) with hNatDegreeLeN
  set I : rInProof_4 → FamImpl w (Box (e.matrixInProof_10 a Q)) := fun i =>
    comapSubmodule (proj (e (Sum.inr i))) (projInProof_2 _) (J' (e (Sum.inr i))) with hId
  have hLinearIndependentGt : famBox_6 e fixInProof_2 J' famZMod_32 = add (sumLeMul_3 P) (sumLeMul_3 I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have hlowImpl : ∀ π, (fun o => zMod_48 e a π (B' o)) = fun o => zMod_48 e a π (B o) := by
    intro π; funext o
    simp only [hMvPolynomialIdentity_70, zMod_48]
    rw [mvPolynomialIdentity_309 e _ (hc o)]
  have hupImpl : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [hMvPolynomialIdentity_70]
    rw [mvPolynomialEqZMod]
    simp [hπ]
  have hInrIdentity_5 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [hMvPolynomialIdentity_70]
    rw [mvPolynomialEqInr_2]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (famZMod_32 π).Y (fun o => zMod_48 e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (famZMod_32 π).Y (fun o => zMod_48 e a π (B' o))
    rw [hupImpl π hπ, hlowImpl π]
  have hI : (sumLeMul_3 I).Y B = (sumLeMul_3 I).Y B' :=
    foldrIdentity_25 I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [hInrIdentity_5 i]
  rw [boxMidIdentityEq _ F, boxMidIdentityEq _ F, hLinearIndependentGt]
  show dist (F ⊞₂ ((sumLeMul_3 P).Y B ⊞₂ (sumLeMul_3 I).Y B)) (F ⊞₂ ((sumLeMul_3 P).Y B' ⊞₂ (sumLeMul_3 I).Y B')) ≤ _
  rw [distIdentityMatrixConditionEq hβ indepInProof_46 ((sumLeMul_3 P).fix B hB) ((sumLeMul_3 I).fix B hB),
    distIdentityMatrixConditionEq hβ indepInProof_56 ((sumLeMul_3 P).fix B' hB') ((sumLeMul_3 I).fix B' hB'), hI]
  refine le_trans (distBound _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (nodupLeDist hβ P hB hB' indepInProof_46 indepInProof_56 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := comapSubmodule (proj (e.up π₀)) (projInProof_2 _) (J' (e.up π₀)) with hUdImpl
  set V := comapSubmodule (zMod_48 e a π₀) (zMod_44 e fixInProof_2 π₀) (famZMod_32 π₀) with hDerivBound
  have hV : V.Y B = V.Y B' := by
    show (famZMod_32 π₀).Y (fun o => zMod_48 e a π₀ (B o)) = (famZMod_32 π₀).Y (fun o => zMod_48 e a π₀ (B' o))
    rw [hlowImpl π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [distIdentityMatrixConditionEq hβ indepInProof_46 (U.fix B hB) (V.fix B hB), distIdentityMatrixConditionEq hβ indepInProof_56 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (distBound _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, boxMidIdentityEq F, boxMidIdentityEq F]
  have hsh : (fun o => B' o (e.up π₀)) = mvPolynomialPolynomial_2 (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [hMvPolynomialIdentity_70, mvPolynomialPolynomial_2, Function.comp]
    rw [mvPolynomialEqZMod]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [hsh]

end Frame

end ArtinLSeries.BoxShearEstimates.BoxStTheory
