import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableHeightBounds.ResidueComputable
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.E.CharZeroIsAlgClosedCondition_2
open ProjectiveVarieties.E.MapMonomialFinrankOfPiTheory (mvPolynomialPolynomial_3 singleIdentity_18 mvPolynomialEqT)
open Fintype (card)
namespace ProjectiveVarieties.C
theorem PolynomialMonicCondition.aevalEquivEqMinpoly {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) :
    (∀ q : _ → AddSubmonoidSubmoduleCarrier N A, map ψ (∑ j, q j * mvPolynomialPolynomial_3 c G j) = ∑ j, map ψ (q j) * mvPolynomialPolynomial_3 c (toAffinePoint ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : AddSubmonoidSubmoduleCarrier N A) = X l ^ e) ∧ ∀ n e, matrixInProof_125 (mvPolynomialPolynomial_3 c (toAffinePoint ψ G)) n e = (matrixInProof_125 (mvPolynomialPolynomial_3 c G) n e).map ψ := by
  have e : ∀ j, mvPolynomialPolynomial_3 c (toAffinePoint ψ G) j = map ψ (mvPolynomialPolynomial_3 c G j) := fun j => (singleIdentity_18 ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, matrixInProof_125, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem PolynomialMonicCondition.hom (o : ConductorGenConditionEffectiveData) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → AddSubmonoidSubmoduleCarrier N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (mvPolynomialPolynomial_3 c G j).IsHomogeneous (disjointCen c d j) := by
  obtain j | j := j
  · rw [mvPolynomialPolynomial_3, disjointCen, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [mvPolynomialPolynomial_3, disjointCen, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem PolynomialMonicCondition.finrankLeMinpoly (o : ConductorGenConditionEffectiveData) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → AddSubmonoidSubmoduleCarrier N A} : ComplexCarrier c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ subringInProof_3 (gen (mvPolynomialPolynomial_3 c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [mvPolynomialPolynomial_3, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem PolynomialMonicCondition.ackMembership (o : ConductorGenConditionEffectiveData) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → AddSubmonoidSubmoduleCarrier N K) :
    (∀ Z, SubalgebraSubalgebraCondition Z c e G → SubalgebraSubalgebraCondition (φ '' Z) c e (toAffinePoint φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → SubalgebraSubalgebraCondition Z c e (toAffinePoint φ G) → SubtypeCondition c O G := by
  have i : ∀ {Z} {f : AddSubmonoidSubmoduleCarrier N K}, subalgebraInProof Z e f → subalgebraInProof (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z constantCoeffEqAdd h => ?_⟩
  · exact ((aevalEquivEqMinpoly (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((aevalEquivEqMinpoly φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace constantCoeffEqAdd : Z ⊆ Set.range ψ := fun x a => (constantCoeffEqAdd a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => mvPolynomialEqT ψ fun α => constantCoeffEqAdd ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (finrankLeMinpoly o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show toAffinePoint ψ G₀ = toAffinePoint φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => mvPolynomialEqT ψ fun α => constantCoeffEqAdd ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * mvPolynomialPolynomial_3 c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((aevalEquivEqMinpoly (c := c) ψ G₀).2.1 l e).trans (b.trans ((aevalEquivEqMinpoly ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (mvPolynomialPolynomial_3 c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open PolynomialMonicCondition in
theorem ackMembershipElimMap_2 : ConductorGenConditionEffectiveData → ValuationSubringCondition_6 := by
  refine fun o => ⟨ackMembership o, ?_⟩
  obtain ⟨f, hf, elimInProof_5⟩ := o.effectiveInProof_13
  obtain ⟨g, hg, ssImpl⟩ := o.effectiveInProof_12
  obtain ⟨C₀, hC, k⟩ := renameEqCoeff o.searchInProof hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have isDedekindDomainHeightOneSpectrum : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), disjointCen c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have hCardEqCardFin : ∀ x ≤ e, card (subringInProof_17 N x) ≤ p := fun x a => (isTranscendenceBasisEqTrdeg _ fun α h => kBound_8 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have w2Impl : card (subringInProof_17 N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), subringInProof_17 N (e - disjointCen c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((hCardEqCardFin e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hCardEqCardFin _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (matrixInProof_125 (mvPolynomialPolynomial_3 c G) (fun j => e - disjointCen c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := ssImpl m _ _ K (matrixInProof_125 (mvPolynomialPolynomial_3 c G) (fun j => e - disjointCen c d j) e) M (max 1 H) w2Impl M0 (le_max_left _ _)
    (fun i j => T2Impl.mono (o.smoothHypersurfaces_3 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(aevalEquivEqMinpoly _ G₀).2.2]
    refine existsMvPolynomialAeval O _ ?_
    rw [← (aevalEquivEqMinpoly _ G₀).2.2]
    have hm := hom (c := c) o (G := toAffinePoint (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact yEqZero_3 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (elimInProof_5 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, isDedekindDomainHeightOneSpectrum j⟩) ((PolynomialMonicCondition.finrankLeMinpoly o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (finsuppAntidiagIffDegree.1 α.2))) e (isHomogeneous_monomial _ (finsuppAntidiagIffDegree.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, y1Impl, y2⟩ := mvPolynomialEqRange (c := C') (Sum.elim (fun a : Fin q × subringInProof_17 N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((hCardEqCardFin d (by omega)).trans (by omega : p ≤ m))
      have x2Impl := Nat.mul_le_mul (le_add_self.trans w2Impl) (le_self_add.trans w2Impl)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    y1Impl (.inl (j, ⟨α, finsuppAntidiagIffDegree.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(subringMonomial _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (idealEqFinrank _ γ).imp_right fun ⟨β, q⟩ => q ▸ y1Impl (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (bindEqAdd _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((isDedekindDomainHeightOneSpectrum j).trans (by omega))⟩) e2 ⟨.single l e, finsuppAntidiagIffDegree.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end ProjectiveVarieties.C
