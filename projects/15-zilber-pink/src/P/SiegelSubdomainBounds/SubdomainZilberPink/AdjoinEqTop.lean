import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubgroupRingAut
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubmoduleCompletion

set_option autoImplicit false
namespace SymplecticEmbeddingZilberPink.NormalCoreNormalCoreLeTheory
open Matrix SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.IsDomainHenselianLocalRingCondition SubdomainZilberPink.Top Set
open SiegelModularVarieties hiding ClosedImpl ClosedCondition monotoneInProof_2 dim polynomialMvPolynomial_2 ClosedConditionCondition ClosedConditionCondition_2 ClosedConditionCondition_3 formsImpl ArithmeticActionCondition IsFormImpl OpensDifferentiableAtToMulData
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {ν : Pt g → ℝ}

theorem mvPolynomialEqAdjoin (l1 : coefficientNormImpl) (D : CardSubMembershipCondition 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ lieComap ≤ 𝔥, a γ '' existsSurjectiveMapRingHom 𝔨 = existsSurjectiveMapRingHom lieComap := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ∀ Y, OfRealFromRowsCondition τ Y → OfRealFromRowsCondition (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (matrixSymplecticGroup g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (submoduleInProof_81 U).map ψ = submoduleInProof_81 V := fun U V s h => by
    rw [submoduleInProof_81, submoduleInProof_81, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → submoduleInProof_81 (𝔩 : Set (matrixSymplecticGroup g ℚ)) ≤ submoduleInProof_81 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let lieComap : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : lieComap ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 lieComap le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have prodEqMul := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := submoduleInProof_81 𝔥) (q := submoduleInProof_81 𝔥) fun Y h => prodEqMul.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, hZImpl, e⟩ := prodEqMul.ge Y.2
      exact ⟨⟨Z, hZImpl⟩, Subtype.ext e⟩
  refine ⟨lieComap, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ existsSurjectiveMapRingHom 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, e3Impl⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (e3Impl γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, hZImpl, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : submoduleInProof_81 (𝔥 : Set (matrixSymplecticGroup g ℚ))) = ⟨Z, mono _ le hZImpl⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', hZImpl, c'⟩, e⟩

theorem ratDifferentiableOnMem (D : CardSubMembershipCondition 𝔥 a j ν) (γ : G) {f : Pt g → ℂ} (h : f ∈ castGtDet 𝔥) : (fun τ => f (a γ τ)) ∈ castGtDet 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := PtsTailGtCondition.submatrixLeTrace ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.differentiableAtGtTop γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have h6Impl : 0 ≤ sumIffAeval (a γ τ) := add_nonneg zero_le_one (PtsTailGtCondition.traceNonneg _)
  have h7 : sumIffAeval (a γ τ) ≤ C' * sumIffAeval τ := by rw [sumIffAeval, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h6Impl h7 n) (pow_nonneg h6Impl n) (abs_nonneg C)

theorem adjoinEqTop_6 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (n2Impl : F.submoduleMatrix_16) (q : F.SubgroupClosedCondition) : ExplicitConstantsFormCondition := by
  intro iffClosedForms isSymmEqFromRows singleMembership g 𝔥 G _ a j ν d totalDegreeIffEval τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have i1Impl : ∀ γ, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have i2Impl : ∀ γ, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, existsZModIsOfFinAddOrder⟩ := isSymmEqFromRows g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, inlEqMvPolynomial, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ subgroupInProof_19 𝔥, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ x = arithmeticActionImpl δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have lieLeNorm : ∀ γ (δ : submoduleAddSubmonoid g), (∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ x = arithmeticActionImpl δ.1 x) → ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ⁻¹ x = arithmeticActionImpl (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← arithmeticActionIdentity_2 l2Impl δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), i2Impl γ x hx]
  have matrixIdentity_5 : ∀ γ γ' (δ δ' : submoduleAddSubmonoid g), (∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ x = arithmeticActionImpl δ.1 x) → (∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ' x = arithmeticActionImpl δ'.1 x) →
      ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a (γ * γ') x = arithmeticActionImpl (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, arithmeticActionIdentity_12 l2Impl _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (subgroupInProof_19 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ x = arithmeticActionImpl δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (arithmeticActionEqLinearMap l2Impl x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', matrixIdentity_5 _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, lieLeNorm _ _ v⟩ }
  have hFiniteIndexEqBy : Γ.FiniteIndex := by
    obtain ⟨Λ, hPowIdentityIdentity_4, h⟩ := totalDegreeIffEval
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, matrixIdentity_5 _ _ _ _ (lieLeNorm _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite hPowIdentityIdentity_4.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ existsSurjectiveMapRingHom 𝔥, inrBound (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) Γ E = inrBound a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have ssImpl : ∀ E ⊆ existsSurjectiveMapRingHom 𝔥, inrBound a ⊤ (inrBound a G₁ E) = inrBound a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have cjImpl : ∀ γ, ∀ E ⊆ existsSurjectiveMapRingHom 𝔥, a γ '' inrBound a G₁ E = inrBound a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, inlEqMvPolynomial.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, inlEqMvPolynomial.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed (existsSurjectiveMapRingHom 𝔥) (castGtDet 𝔥) W ∧ inrBound a G₁ W = W := fun W =>
    (existsZModIsOfFinAddOrder Γ W).trans (and_congr_right fun h => by rw [st W (isClosedIffTop.1 h).1])
  obtain ⟨p1, p⟩ := singleMembership g 𝔥 _ _ _ 1 d0 Γ hFiniteIndexEqBy
  obtain ⟨⟨p2, -, primrecGtPair, p3Impl, hPrimrecGt⟩, primrecGt, -⟩ := p τ hτ
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := q _ G a ⊤ (existsSurjectiveMapRingHom 𝔥) _ (analyticOnInProof 𝔥 a j ν ⊤) _ (ArithmeticActionCondition 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := isClosedIffTop.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨isClosedIffTop.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← cjImpl γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, primrecGtUnpair, wittVector⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, i2Impl γ x u⟩
      refine ⟨_, ratDifferentiableOnMem d γ⁻¹ u1, primrecGtUnpair, ?_⟩
      rintro _ ⟨y, y1Impl, rfl⟩
      exact (congrArg f (i1Impl γ y (h1 y1Impl))).trans (wittVector y y1Impl))
    (fun W => (iffClosedForms g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((isClosedIffTop.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, k1Impl, k2Impl, rfl⟩ γ -
      obtain ⟨lieComap, b1Impl, b2Impl⟩ := mvPolynomialEqAdjoin l1 d γ 𝔨 k1Impl
      exact ⟨lieComap, b1Impl, b2Impl ▸ k2Impl.image _, by rw [st _ (generalPositionDominates k1Impl), st _ (generalPositionDominates b1Impl), cjImpl γ _ (generalPositionDominates k1Impl), b2Impl]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1Impl, k2Impl, e⟩ => ⟨_, ⟨𝔨, k1Impl, k2Impl, rfl⟩, by
      rw [st _ (generalPositionDominates k1Impl)]; exact e.trans (ssImpl _ (generalPositionDominates k1Impl)).symm⟩, by
      rintro ⟨_, ⟨𝔨, k1Impl, k2Impl, rfl⟩, rfl⟩
      exact ⟨𝔨, k1Impl, k2Impl, by rw [st _ (generalPositionDominates k1Impl)]; exact ssImpl _ (generalPositionDominates k1Impl)⟩⟩) ⟨primrecGtPair, hPrimrecGt⟩
  have hu : ∀ W, isGaloisLeFinrank (fun p q => ∃ γ, q = a γ p) W = inrBound a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((iffClosedForms g 𝔥 G a j ν d ⊤ W).1 h).2, q4Impl.1, ?_, q4Impl.2⟩, q5 primrecGt,
    n2Impl _ _ _ _ q1Impl q4Impl (q5 primrecGt)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show isGaloisLeFinrank (fun p q => ∃ γ ∈ Γ, q = arithmeticActionImpl γ.1.1 p) {x} = inrBound (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← ssImpl _ s]
    exact q2Impl _ b
  · rw [show chains _ _ _ = _ from q3Impl]
    exact p3Impl

end SymplecticEmbeddingZilberPink.NormalCoreNormalCoreLeTheory
