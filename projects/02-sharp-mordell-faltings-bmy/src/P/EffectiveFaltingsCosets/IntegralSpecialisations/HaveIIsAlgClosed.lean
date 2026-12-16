module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamIffSubmodule
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinsetSumDerivationApply
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationLtOne
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CorollariesLogCotangentCondition_20
open CorollariesLogCotangentCondition_10

theorem lamIffSubmodule_3 {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, heImpl, -, hspanImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have hexpImpl : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [hexpImpl, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (algebraMapMemSubmodule (heImpl s))
  · intro i
    rw [hexpImpl]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (hspanImpl (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem existsValuationSubringPoint (hIS : MvPolynomialHomogeneousCondition) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) (ω : LogForms ρ) (G : ω.GroupLaw)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.Point E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, LogForms.Point.SrcCompatAevalIffTgtData γ x → IntegralAtImpl ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.Point E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.AevalCondition o x ∧ LogForms.Point.SrcCompatAevalIffTgtData P x :=
    fun P => LogForms.Point.existsPointSmul hρ (P : ω.Point E)
  choose optionEquivLeftEqPolynomial pointSubmodule hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (pointSubmodule P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (pointSubmodule P) (hxc P).2).2 ⟨optionEquivLeftEqPolynomial P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end CorollariesLogCotangentCondition_20

open CorollariesLogCotangentCondition_3 CorollariesLogCotangentCondition_10 CorollariesLogCotangentCondition_20

theorem haveIIsAlgClosed_3 : CorollariesLogCotangentCondition_20 := by
  intro hCK hIT hSI hIS hFG transcendentalZMod k _ _ r ι ρ hρ ω G hSp hClosureMembership _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, hCmax⟩ := hCK k r ι ρ hρ ω hSp hClosureMembership E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have heImpl : ∀ t, (∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ∧ derivationInProof_13 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, hlam⟩ := lamIffSubmodule_3 e
  have hLamEqLtOfLeOfLt : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ∧ derivationInProof_13 ω o ξ D = t :=
    fun t ht => (heImpl t).2 ((hlam K t).1 ht)
  by_cases hallImpl : ∀ D' : Derivation E C C, D' = 0
  · have hkill : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := algebraMapIdentity_19 (C := C)
        (FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [hallImpl D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← heImpl t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hkill D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at hallImpl
    obtain ⟨D', hD'⟩ := hallImpl
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, hCmax f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← hvImpl]
      exact hf v
    have hLamEqZero : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a o ξ v = 0 := by
      intro v i
      have hNMembership : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (hlam K _).2 ((heImpl _).1 ⟨_, hNMembership, rfl⟩) i
    have hSubmoduleEqBy_11 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (hlam E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have logHeightLeFinrank : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.value a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, hDe⟩ := (heImpl _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext hvImpl]
      exact (derivationEqValue ω o ξ D a).symm.trans (congrFun hDe a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := hIT k r ι ρ hρ ω G hSp hClosureMembership E C K o ξ h hξ hmax m p e lam hSubmoduleEqBy_11 hLamEqZero logHeightLeFinrank
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.value a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have hn0Impl : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ hn0Impl]
    have hDerivation_6 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.value a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, finiteDimensionalInProof_43, hHll⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', hCone_20, -, hAlgebraMapIdentity_20⟩ := realEqCell ξ hξ (fun j l => algebraMap C K (y j l)) F finiteDimensionalInProof_43
    obtain ⟨T₁, hT₁⟩ := existsValuationSubringPoint hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (valuationLtOne_7 ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, hZcLeLog_2⟩ := transcendentalZMod k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, hDerivation_6 j⟩) ⟨D', hD'⟩
      (fun _ h0 => valueEqZero_231 (w' := w) hN' hLamEqLtOfLeOfLt one_pos hrel hSp h hξ h0)
      (fun _ hs => valueEqZero_285 (w' := w) hN' hLamEqLtOfLeOfLt one_pos hrel hSp hClosureMembership h hξ hs) F' hCone_20 (T₁ ∪ T₂)
    have hAevalIdentity_4 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (valuationLtOne_7 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := hAlgebraMapIdentity_20 (rename (fun i => (some i.1, i.2)) q) (by
      rw [hAevalIdentity_4]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, hxrel⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := hxrel (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', hHxrel, hValueIdentity_2, hHfxHspec, hHxrel_2, hToAlgHomIdentity⟩ := hx₀ x (fun l => hHll γ hγ x o hx hxo l) hxq hxrel
    obtain ⟨O, hOT, hnot⟩ := hZcLeLog_2 (fun i => x' (some i.1, i.2)) (fun i => hValueIdentity_2 _)
      (fun q₁ hq₁ => by
        have h1 := hHfxHspec (rename (fun i => (some i.1, i.2)) q₁) (by rw [hAevalIdentity_4, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at hToAlgHomIdentity
        exact hToAlgHomIdentity)
    have hint : IntegralAtImpl ω.Λ O x := hT₁ O (fun t ht => hOT t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : IntegralAtImpl ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext hHxrel
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' hHfxHspec hHxrel_2 O (fun t ht => hOT t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end Corollaries.LogCotangent
