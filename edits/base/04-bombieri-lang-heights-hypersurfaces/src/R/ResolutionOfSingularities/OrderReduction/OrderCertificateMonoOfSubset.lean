import Mathlib
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificate

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace FunctorialResolutionTheory

theorem opensMemSupport {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : PrincipalizationCertificate W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ) ∧ OrderCertificate W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  -- by cases on `h`, through the recursor (the certificates are not an inductive type)
  exact PrincipalizationCertificate.rec
    (motive_1 := fun W p I m Mem Z _ =>
          ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
          (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
            ((Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ) ∧ OrderCertificate W p N μ Mem Z) ∨
          (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
            (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
            ∀ (z : ↥W) (hz : z ∈ Z.support),
              PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
                ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)))
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (fun h => Or.inl h) (fun hm => Or.inr (Or.inl hm))
    (fun M N μ hI hM hmuImpl hZImpl hcert _ =>
      Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, hmuImpl, hZImpl, hcert⟩)))
    (fun U hU hcert _ => Or.inr (Or.inr (Or.inr ⟨U, hU, hcert⟩)))
    (fun _ => trivial) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) h

theorem principalizationCertificateMem_2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ) ∧ OrderCertificate W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    PrincipalizationCertificate W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, hmuImpl, hZImpl, hcert⟩ | ⟨U, hU, hcert⟩
  · exact PrincipalizationCertificate.memoryImpl h
  · exact PrincipalizationCertificate.largeImpl h
  · exact PrincipalizationCertificate.toOrder M N μ hI hM hmuImpl hZImpl hcert
  · exact PrincipalizationCertificate.localize U hU hcert

theorem opensMemSupport_2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    PrincipalizationCertificate W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ) ∧ OrderCertificate W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            PrincipalizationCertificate (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨opensMemSupport, principalizationCertificateMem_2⟩

theorem principalizationCertificateMem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (hmuImpl : m ≤ μ)
    (hZImpl : (Z.support : Set ↥W) ⊆ orderAtLeastLocus N μ)
    (hcert : OrderCertificate W p N μ Mem Z) :
    PrincipalizationCertificate W p I m Mem Z := by
  refine PrincipalizationCertificate.toOrder M N μ hI ?_ hmuImpl hZImpl hcert
  rw [hM]
  exact Set.empty_subset Mem

private theorem forall_principalizationCertificate_of_subset {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : PrincipalizationCertificate W p I m Mem Z) :
    ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincipalizationCertificate W p I m Mem' Z := by
  refine PrincipalizationCertificate.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincipalizationCertificate W p I m Mem' Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCertificate W p N μ Mem' Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem Mem' hsub
    exact PrincipalizationCertificate.memoryImpl (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm Mem' _
    exact PrincipalizationCertificate.largeImpl hm
  · intro W p I m Mem Z M N μ hI hM hmuImpl hZImpl _ ih Mem' hsub
    exact PrincipalizationCertificate.toOrder M N μ hI (Set.Subset.trans hM hsub) hmuImpl hZImpl (ih Mem' hsub)
  · intro W p I m Mem Z U hU _ ih Mem' hsub
    refine PrincipalizationCertificate.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem Mem' hsub
    exact OrderCertificate.memoryImpl (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z hmuImpl Mem' _
    exact OrderCertificate.largeImpl hmuImpl
  · intro W p N μ Mem Z U hU _ ih Mem' hsub
    refine OrderCertificate.localizeImpl U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH hNsubH hZH J hJnone hJcomp hJloc _ ih Mem' hsub
    refine OrderCertificate.sizeBound U hU H hH hNsubH hZH J hJnone hJcomp ?_ ?_
    · intro z hz JzImpl hJz x hx
      exact hJloc z hz JzImpl hJz x fun hmem => hx (hsub hmem)
    · intro z hz JzImpl hJz
      exact ih z hz JzImpl hJz (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem')
        (Set.preimage_mono hsub)

theorem principalizationCertificate_mono_of_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem Mem' : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ Mem')
    (h : PrincipalizationCertificate W p I m Mem Z) :
    PrincipalizationCertificate W p I m Mem' Z := by
  exact forall_principalizationCertificate_of_subset h Mem' hsub

private theorem forall_orderCertificate_of_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : OrderCertificate W p N μ Mem Z) :
    ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCertificate W p N μ Mem' Z := by
  refine @OrderCertificate.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ Mem' : Set ↥W, Mem ⊆ Mem' → PrincipalizationCertificate W p I m Mem' Z)
    (fun W p N μ Mem Z _ => ∀ Mem' : Set ↥W, Mem ⊆ Mem' → OrderCertificate W p N μ Mem' Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem Mem' hs
    exact PrincipalizationCertificate.memoryImpl (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm Mem' _
    exact PrincipalizationCertificate.largeImpl hm
  · intro W p I m Mem Z M N μ hI hM hmuImpl hZImpl _ ih Mem' hs
    exact PrincipalizationCertificate.toOrder M N μ hI (Set.Subset.trans hM hs) hmuImpl hZImpl (ih Mem' hs)
  · intro W p I m Mem Z U hU _ ih Mem' hs
    exact PrincipalizationCertificate.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem Mem' hs
    exact OrderCertificate.memoryImpl (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z hmuImpl Mem' _
    exact OrderCertificate.largeImpl hmuImpl
  · intro W p N μ Mem Z U hU _ ih Mem' hs
    exact OrderCertificate.localizeImpl U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' Mem') (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH hNsubH hZH J hJnone hJcomp hJloc _ ih Mem' hs
    refine OrderCertificate.sizeBound U hU H hH hNsubH hZH J hJnone hJcomp ?_ ?_
    · intro z hz JzImpl hJImpl x hx
      exact hJloc z hz JzImpl hJImpl x fun hm => hx (hs hm)
    · intro z hz JzImpl hJImpl
      exact ih z hz JzImpl hJImpl (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem')
        (Set.preimage_mono hs)

theorem orderCertificate_mono_of_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem Mem' : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ Mem')
    (h : OrderCertificate W p N μ Mem Z) :
    OrderCertificate W p N μ Mem' Z := by
  exact forall_orderCertificate_of_subset h Mem' hsub

end FunctorialResolutionTheory
