module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
open MvPolynomial Pointwise

variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem aevalEqZero_114 {P : S.G.Point K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.supportMatrix P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.supportMatrixIffSpecialises P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem supportMatrixEqZero {P : S.G.Point K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.supportMatrix P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.supportMatrix P, aeval p.1.rep (f i) = 0 := by
  have h0 := aevalEqZero_114 S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem isHomogeneousNeZero_4 {P : S.G.Point K} {p : S.G.Point S.E} (hp : p ∉ S.supportMatrix P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.supportMatrix P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix P) p := fun h => hp ((S.supportMatrixIffSpecialises P p).1 h)
  unfold UltrafilterTendstoTendstoCharZero.MvPolynomialIsHomogeneousCondition_8 at h
  push_neg at h
  exact h

private theorem aevalIdentity_489 (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem aevalIff_68 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.Point S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.arithmeticActionImpl τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.arithmeticActionImpl τ p).SrcCompatAevalIffTgtData fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof p)
  obtain ⟨u, hu, hrep⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hx (LogForms.Point.repInProof (S.arithmeticActionImpl τ p))
  rw [hrep, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [aevalIdentity_489, map_eq_zero_iff _ τ.injective]

private theorem spaceNeMvPolynomial {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have hPolynomialIdentity_4 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have hmapImpl : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (hmapImpl σ) (hmapImpl σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, hPolynomialIdentity_4, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem supportMatrixEqPoint (hC : AddSubgroupPointCondition) {P : S.G.Point K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.Point S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.Point S.E), S.supportMatrix P = (H : Set (S.G.Point S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.arithmeticActionImpl τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, hAddSubgroupDistinct⟩ := UltrafilterTendstoTendstoCharZero.AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup S hG₀
  obtain ⟨-, hfi, hdivImpl, K₀, _, _, _, _, Z, -, hZImpl⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.arithmeticActionImpl τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := hdivImpl n hn p hp
    rw [map_nsmul]
    exact hAddSubgroupDistinct _ (AddSubgroup.mem_top _)
  have hvan : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, hPolynomialIdentity_4, hO, hN, hNO⟩ := spaceNeMvPolynomial S hq
    have wittVector_115 : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero hPolynomialIdentity_4 hP0
    have hprodImpl : ∀ p ∈ S.supportMatrix Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN wittVector_115 p
    obtain ⟨q', hHq_10, hq'⟩ := supportMatrixEqZero S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) hprodImpl
    obtain ⟨τ, rfl⟩ := hO q' hHq_10
    rw [← aevalIff_68 S τ g hq]
    refine hq' _ ?_
    rw [hZImpl]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.supportMatrix P := by
    intro g hg
    by_contra hgPImpl
    obtain ⟨q, e, hq, hPowBound_79, hEvalIdeal⟩ := isHomogeneousNeZero_4 S hgPImpl
    exact hEvalIdeal (hvan q e hq (aevalEqZero_114 S hq hPowBound_79) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.Point S.E ⧸ G₀) := Fintype.ofFinite _
  have memFieldRange_3 : ∀ c p : S.G.Point S.E, p ∈ S.supportMatrix (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [UltrafilterTendstoTendstoCharZero.MemVaddSetIffNegVaddMemVaddMemVaddTheory.supportMatrixIdentity_2, hZImpl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have honeImpl : ∃ c : S.G.Point S.E, ∀ y ∈ S.supportMatrix P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y hyP hyc using hno
    choose q e hq hqc hqyImpl using fun c => isHomogeneousNeZero_4 S ((memFieldRange_3 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.Point S.E ⧸ G₀)).image Quotient.out
    have hprodImpl : ∀ p ∈ S.supportMatrix P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.Point S.E ⧸ G₀)))
        (hqc _ p ((memFieldRange_3 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := supportMatrixEqZero S T q e (fun c _ => hq c) hprodImpl
    exact hqyImpl c (hc _ (hyP c))
  obtain ⟨c, hc⟩ := honeImpl
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
