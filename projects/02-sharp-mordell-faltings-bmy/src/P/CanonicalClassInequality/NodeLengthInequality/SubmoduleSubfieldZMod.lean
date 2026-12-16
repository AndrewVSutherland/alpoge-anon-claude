import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.ValuationSubringOverCondition_7

open FunctionFieldCurves IntermediateField

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [Algebra L K]
  [IsScalarTower L Ω K]

def derivationInProof_104 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' c f := by simp [Algebra.smul_def, D.leibniz, h]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivationIdentity_84 (D : Derivation ℤ K K) (h : ∀ c : L, D (algebraMap L K c) = 0) (f : K) :
    derivationInProof_104 D h f = D f := rfl

theorem isAlgebraicAlgebraMap_9 {t : Ω} {x : K} (hL : ElimInrCondition L t) (mvPowerSeriesPderiv : ElimInrCondition Ω x) :
    Algebra.IsAlgebraic L⟮algebraMap Ω K t, x⟯ K := by
  set E := L⟮algebraMap Ω K t, x⟯
  have hx : x ∈ E := subset_adjoin L _ (by simp)
  have hmapImpl : ∀ a : L⟮t⟯, algebraMap Ω K a ∈ E := by
    intro a
    have hle : (L⟮t⟯).map (IsScalarTower.toAlgHom L Ω K) ≤ E := by
      rw [adjoin_map, Set.image_singleton]
      exact adjoin.mono _ _ _ (by simp)
    exact hle ⟨a, a.2, rfl⟩
  let f : L⟮t⟯ →+* E := ((algebraMap Ω K).comp (L⟮t⟯).val.toRingHom).codRestrict E hmapImpl
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext ((algebraMap Ω K).injective (congrArg Subtype.val hab))
  have hIsAlgebraicIdentity_23 : ∀ w : Ω, IsAlgebraic E (algebraMap Ω K w) := fun w =>
    (hL.alg.isAlgebraic w).ringHom_of_comp_eq f (algebraMap Ω K) hf (by ext; rfl)
  set E₂ := adjoin E (Set.range (algebraMap Ω K))
  have : Algebra.IsAlgebraic E E₂ := isAlgebraic_adjoin fun y ⟨w, hw⟩ => hw ▸ (hIsAlgebraicIdentity_23 w).isIntegral
  have hrange : ∀ w : Ω, algebraMap Ω K w ∈ E₂.toSubfield := fun w => subset_adjoin E _ ⟨w, rfl⟩
  have hle : Ω⟮x⟯ ≤ E₂.toSubfield.toIntermediateField hrange :=
    adjoin_le_iff.2 (by simpa using E₂.algebraMap_mem ⟨x, hx⟩)
  let f₂ : Ω⟮x⟯ →+* E₂ := (Ω⟮x⟯).val.toRingHom.codRestrict E₂ fun a => hle a.2
  have hf₂ : Function.Injective f₂ := fun a b hab => by
    have h := congrArg Subtype.val hab
    exact Subtype.ext h
  have : Algebra.IsAlgebraic E₂ K := ⟨fun z =>
    (mvPowerSeriesPderiv.alg.isAlgebraic z).ringHom_of_comp_eq f₂ (RingHom.id K) hf₂ (by ext; rfl)⟩
  exact Algebra.IsAlgebraic.trans E E₂ K

theorem pEqZero {t : Ω} {x : K} (hL : ElimInrCondition L t) (mvPowerSeriesPderiv : ElimInrCondition Ω x) :
    AlgebraicIndependent L fun o : Option Unit => o.elim x fun _ => algebraMap Ω K t := by
  rw [AlgebraicIndependent.option_iff, algebraicIndependent_unique_type_iff]
  refine ⟨hL.trans.ringHom_of_comp_eq (RingHom.id L) (algebraMap Ω K) Function.surjective_id
    (algebraMap Ω K).injective (by ext; simp [IsScalarTower.algebraMap_apply L Ω K]), ?_⟩
  let B := (IsScalarTower.toAlgHom L Ω K).range
  have hB : Transcendental B x :=
    mvPowerSeriesPderiv.trans.ringHom_of_comp_eq (IsScalarTower.toAlgHom L Ω K).rangeRestrict (RingHom.id K)
      (IsScalarTower.toAlgHom L Ω K).rangeRestrict_surjective Function.injective_id (by ext; rfl)
  refine hB.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
  rintro _ ⟨_, rfl⟩
  exact ⟨t, rfl⟩

theorem isAlgebraicInProof_72 (K₀ : IntermediateField L K) (a b : K₀) (h : Algebra.IsAlgebraic L⟮(a : K), (b : K)⟯ K) :
    Algebra.IsAlgebraic L⟮a, b⟯ K₀ := by
  have e : (L⟮a, b⟯).map K₀.val = L⟮(a : K), (b : K)⟯ := by
    rw [adjoin_map, Set.image_pair]; rfl
  let f := ((L⟮a, b⟯).equivMap K₀.val).trans (equivOfEq e)
  exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq f K₀.val.toRingHom f.surjective Subtype.val_injective
    (by ext; rfl)

section SubgroupCoreConditionCondition

variable {k K₀ : Type} [Field k] [Field K₀] [Algebra k K₀]

def submoduleSubfieldZMod_3 (t₀ x₀ a : K₀) : K₀ × K₀ →ₗ[K₀] Ω[K₀⁄k] :=
  (LinearMap.fst K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ t₀) +
    (LinearMap.snd K₀ K₀ K₀).smulRight (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀)

theorem kaehlerDifferential_4 (t₀ x₀ a : K₀) (v : K₀ × K₀) : submoduleSubfieldZMod_3 (k := k) t₀ x₀ a v =
    v.1 • KaehlerDifferential.D k K₀ t₀ + v.2 • (KaehlerDifferential.D k K₀ x₀ - a • KaehlerDifferential.D k K₀ t₀) :=
  rfl

end SubgroupCoreConditionCondition

theorem rangeEqIdeal (hsvImpl : SubElimCondition.CharZeroIntermediateFieldCondition_10) (htf : NumberFieldSubalgebraCondition_7) (hsdImpl : SubmoduleSpanCondition_14) {t : Ω} {x : K} (hL : ElimInrCondition L t)
    (mvPowerSeriesPderiv : ElimInrCondition Ω x) {A A' : Derivation ℤ K K} (hA : DerivationConstFilterParData L t x A A') (Ψ : Finset K) {ω : K × K} {m : ℕ}
    {s : K} (hω : ω ≠ 0) (hm : 0 < m) (hs : s ≠ 0)
    (h : ∀ V : ValuationSubring K, Over L Ω V → ∃ c : K, c ≠ 0 ∧ c⁻¹ • ω ∈ Submodule.span V (matrixIdentity_10 A A' '' Ψ) ∧
      s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V) : False := by
  classical
  have := hL.char
  have hCNotMemAdjoin : ∀ c : L, A (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.const c
  have hMatrixNeHA : ∀ c : L, A' (algebraMap L K c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply L Ω K]; exact hA.vert _
  let S : Finset K := Ψ ∪ Ψ.image A ∪ Ψ.image A' ∪ {algebraMap Ω K t, x, s, ω.1, ω.2, A x}
  let K₀ : IntermediateField L K := adjoin L (S : Set K)
  have mem : ∀ z ∈ S, z ∈ K₀ := fun z hz => subset_adjoin L _ hz
  let pt : K → K₀ := fun z => if hz : z ∈ K₀ then ⟨z, hz⟩ else 0
  have hptImpl : ∀ z ∈ S, (pt z : K) = z := fun z hz => by simp [pt, mem z hz]
  have hΨ : ∀ f ∈ Ψ, f ∈ S ∧ A f ∈ S ∧ A' f ∈ S := fun f hf =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf)),
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩
  have hS : ∀ z ∈ ({algebraMap Ω K t, x, s, ω.1, ω.2, A x} : Finset K), (pt z : K) = z :=
    fun z hz => hptImpl z (Finset.mem_union_right _ hz)
  have ht₀ : (pt (algebraMap Ω K t) : K) = algebraMap Ω K t := hS _ (by simp)
  have hx₀ : (pt x : K) = x := hS _ (by simp)
  have hs₀ : (pt s : K) = s := hS _ (by simp)
  have ha₀ : (pt (A x) : K) = A x := hS _ (by simp)
  have hω₁ : (pt ω.1 : K) = ω.1 := hS _ (by simp)
  have hω₂ : (pt ω.2 : K) = ω.2 := hS _ (by simp)
  set t₀ := pt (algebraMap Ω K t)
  set x₀ := pt x
  set a₀ := pt (A x)
  let dA : Derivation L K₀ K := (derivationInProof_104 A hCNotMemAdjoin).compAlgebraMap K₀
  let hHasFDerivAtContinuousLinear : Derivation L K₀ K := (derivationInProof_104 A' hMatrixNeHA).compAlgebraMap K₀
  have hdA : ∀ y : K₀, dA.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have hLiftKaehlerDifferentialIdentity : ∀ y : K₀, hHasFDerivAtContinuousLinear.liftKaehlerDifferential (KaehlerDifferential.D L K₀ y) = A' y := fun y => by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have hJImpl : ∀ v : K₀ × K₀, dA.liftKaehlerDifferential (submoduleSubfieldZMod_3 t₀ x₀ a₀ v) = v.1 ∧
      hHasFDerivAtContinuousLinear.liftKaehlerDifferential (submoduleSubfieldZMod_3 t₀ x₀ a₀ v) = v.2 := by
    intro v
    simp only [kaehlerDifferential_4, map_add, map_sub, map_smul, hdA, hLiftKaehlerDifferentialIdentity, ht₀, hx₀, ha₀, hA.filterInProof_3, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    constructor <;> ring
  have hspanImpl := htf L K₀ t₀ x₀ (isAlgebraicInProof_72 K₀ t₀ x₀ (by rw [ht₀, hx₀]; exact isAlgebraicAlgebraMap_9 hL mvPowerSeriesPderiv))
  have hD : ∀ f ∈ Ψ, KaehlerDifferential.D L K₀ (pt f) = submoduleSubfieldZMod_3 t₀ x₀ a₀ (pt (A f), pt (A' f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    have hmem : KaehlerDifferential.D L K₀ (pt f) ∈
        Submodule.span K₀ {KaehlerDifferential.D L K₀ t₀, KaehlerDifferential.D L K₀ x₀} := by
      rw [hspanImpl]; exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 hmem
    have e1 := congrArg dA.liftKaehlerDifferential hpq
    have e2 := congrArg hHasFDerivAtContinuousLinear.liftKaehlerDifferential hpq
    simp only [map_add, map_smul, hdA, hLiftKaehlerDifferentialIdentity, ht₀, hx₀, hptImpl f h1, hA.filterInProof_3, hA.one, hA.vert,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at e1 e2
    have hq : q = pt (A' f) := Subtype.ext (by rw [hptImpl _ h3]; linear_combination e2)
    have hp : p = pt (A f) - pt (A' f) * a₀ := Subtype.ext (by
      push_cast
      rw [hptImpl _ h2, ha₀, ← hq]
      linear_combination e1)
    rw [← hpq, hp, hq, kaehlerDifferential_4]
    simp only [smul_sub, sub_smul, mul_smul]
    abel
  let g : K → K₀ × K₀ := fun f => (pt (A f) / pt f, pt (A' f) / pt f)
  let matrixMvPolynomial_41 : Finset (K₀ × K₀) := Ψ.image g
  have hMulIdentity_10 : ∀ f ∈ Ψ, submoduleSubfieldZMod_3 t₀ x₀ a₀ (g f) = (pt f)⁻¹ • KaehlerDifferential.D L K₀ (pt f) := by
    intro f hf
    rw [hD f hf, kaehlerDifferential_4, kaehlerDifferential_4]
    simp only [g, div_eq_inv_mul, mul_smul, smul_add]
  have hAddLeL : ∀ V₀ : ValuationSubring K₀, ∀ v ∈ Submodule.span V₀ (matrixMvPolynomial_41 : Set (K₀ × K₀)),
      submoduleSubfieldZMod_3 t₀ x₀ a₀ v ∈ SubElimCondition.submoduleInProof_23 L V₀ := by
    intro V₀ v hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem v hvImpl =>
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hvImpl
      rw [hMulIdentity_10 f hf]
      exact Submodule.subset_span ⟨pt f, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hvImpl hw => rw [map_add]; exact add_mem hvImpl hw
    | smul a v _ hvImpl =>
      have e1 : a • v = (a : K₀) • v := rfl
      have e2 : a • submoduleSubfieldZMod_3 (k := L) t₀ x₀ a₀ v = (a : K₀) • submoduleSubfieldZMod_3 (k := L) t₀ x₀ a₀ v := (algebraMap_smul (A := K₀) a _).symm
      rw [e1, LinearMap.map_smul, ← e2]
      exact Submodule.smul_mem _ a hvImpl
  let dimInProof_29 : K₀ × K₀ := (pt ω.1, pt ω.2)
  have hAlgebraMapIdentity_247 : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) dimInProof_29 = ω := by
    ext <;> simp [dimInProof_29, hω₁, hω₂]
  have hAlgebraMapEqMatrixIdentity : Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' (matrixMvPolynomial_41 : Set (K₀ × K₀)) = matrixIdentity_10 A A' '' (Ψ : Set K) := by
    rw [Finset.coe_image, Set.image_image]
    refine Set.image_congr fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := hΨ f hf
    simp [g, matrixIdentity_10, hptImpl _ h1, hptImpl _ h2, hptImpl _ h3]
  have hSubalgebraIdentity_6 : dimInProof_29 ≠ 0 := fun h0 => hω (by rw [← hAlgebraMapIdentity_247, h0]; ext <;> simp)
  have realInProof_68 : pt s ≠ 0 := fun h0 => hs (by rw [← hs₀, h0]; simp)
  let y : Option Unit → K₀ := fun o => o.elim x₀ fun _ => t₀
  have hkeyImpl : ∀ V₀ : ValuationSubring K₀, (∀ a, algebraMap L K₀ a ∈ V₀) → ∃ c : Unit → K₀,
      (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • (fun _ : Unit => submoduleSubfieldZMod_3 t₀ x₀ a₀ dimInProof_29) i ∈ SubElimCondition.submoduleInProof_23 L V₀) ∧
      pt s * ∏ i, c i ^ m ∈ V₀ ∧ ∀ j, (pt s * ∏ i, c i ^ m) * y j ∈ V₀ := by
    intro V₀ locInl
    obtain ⟨V, hV, hV'⟩ := hsdImpl K₀ K V₀
    have hmemV : ∀ z : K₀, z ∈ V₀ ↔ (z : K) ∈ V := fun z => by rw [← hV, ValuationSubring.mem_comap]; rfl
    have hoverImpl : Over L Ω V := fun c => by
      have hc := (hmemV _).1 (locInl c)
      show algebraMap Ω K (algebraMap L Ω c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact hc
    obtain ⟨c, hc, hPolynomialEqZero_4, h1, h2, h3⟩ := h V hoverImpl
    obtain ⟨c₀, hc₀, hCBound_8, hspImpl⟩ := hV' matrixMvPolynomial_41 dimInProof_29 c hSubalgebraIdentity_6 hc (by rw [hAlgebraMapIdentity_247, hAlgebraMapEqMatrixIdentity]; exact hPolynomialEqZero_4)
    have hu : (c₀ : K) / c ∈ V := by simpa using hCBound_8
    have e : s * (c₀ : K) ^ m = s * c ^ m * ((c₀ : K) / c) ^ m := by
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hc)]
    refine ⟨fun _ => c₀, fun _ => ⟨hc₀, ?_⟩, ?_, ?_⟩
    · show c₀⁻¹ • submoduleSubfieldZMod_3 t₀ x₀ a₀ dimInProof_29 ∈ _
      rw [← map_smul]
      exact hAddLeL V₀ _ hspImpl
    · rw [hmemV]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      exact mul_mem h1 (pow_mem hu m)
    · intro j
      rw [hmemV]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      push_cast
      rw [hs₀, e]
      cases j with
      | none =>
        simp only [y, Option.elim, hx₀]
        rw [mul_right_comm]
        exact mul_mem h3 (pow_mem hu m)
      | some _ =>
        simp only [y, Option.elim, ht₀]
        rw [mul_right_comm]
        exact mul_mem h2 (pow_mem hu m)
  have hind : AlgebraicIndependent L y := by
    refine AlgebraicIndependent.of_comp K₀.val ?_
    convert pEqZero hL mvPowerSeriesPderiv using 1
    funext o
    cases o <;> simp [y, hx₀, ht₀]
  have hfg : (⊤ : IntermediateField L K₀).FG := fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_finset S))
  have hlinImpl : LinearIndependent K₀ fun _ : Unit => submoduleSubfieldZMod_3 (k := L) t₀ x₀ a₀ dimInProof_29 := by
    rw [linearIndependent_unique_iff]
    intro h0
    apply hSubalgebraIdentity_6
    have e1 := (hJImpl dimInProof_29).1
    have e2 := (hJImpl dimInProof_29).2
    rw [h0, map_zero] at e1 e2
    exact Prod.ext (Subtype.ext (by simpa using e1.symm)) (Subtype.ext (by simpa using e2.symm))
  exact hsvImpl L K₀ Unit (fun _ => submoduleSubfieldZMod_3 t₀ x₀ a₀ dimInProof_29) m (pt s) y hfg hlinImpl hm realInProof_68 hkeyImpl hind

end Arithmetic.Parshin.CanonicalClassInequality.ValuationSubringOverCondition_7

namespace Arithmetic.Parshin.CanonicalClassInequality

theorem algebraMapToAlgebra_2 : ArithmeticCondition_250 := by
  intro hsvImpl htf hsdImpl L Ω K _ _ _ _ _ t x hL mvPowerSeriesPderiv A A' hA Ψ ω m s hω hm hs h
  let : Algebra L K := ((algebraMap Ω K).comp (algebraMap L Ω)).toAlgebra
  have : IsScalarTower L Ω K := IsScalarTower.of_algebraMap_eq' rfl
  exact ValuationSubringOverCondition_7.rangeEqIdeal hsvImpl htf hsdImpl hL mvPowerSeriesPderiv hA Ψ hω hm hs h

end Arithmetic.Parshin.CanonicalClassInequality
