import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace transcendentalIsAlgebraic_2

variable {M : ModelInProof}

theorem bMemP_3 {ψ : M.K} {P : ValuationSubring M.K} (hP : Over M.F P) (hψ : ψ ∉ P)
    {b : M.K} (hb : b ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) : b ∈ P := by
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hψ
  let P' : Subalgebra M.F M.K :=
    { carrier := P
      mul_mem' := fun hx hy => P.mul_mem _ _ hx hy
      add_mem' := fun hx hy => P.add_mem _ _ hx hy
      algebraMap_mem' := hP }
  have hle : Algebra.adjoin M.F {ψ⁻¹} ≤ P' := Algebra.adjoin_le (by simpa [P'] using hinv)
  have hsub : ∀ x ∈ Algebra.adjoin M.F {ψ⁻¹}, x ∈ P := fun x hx => by simpa [P'] using hle hx
  let _ : Algebra (Algebra.adjoin M.F {ψ⁻¹}) P := RingHom.toAlgebra
    ((Algebra.adjoin M.F {ψ⁻¹}).val.toRingHom.codRestrict P.toSubring (fun x => hsub _ x.2))
  have : IsScalarTower (Algebra.adjoin M.F {ψ⁻¹}) P M.K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) b := hb
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h1.tower_top (A := P))
  exact y.2

theorem evalCondition_6 {ψ x y : M.K} {A : Subalgebra M.O M.K} (hx : EvalCondition ψ A x)
    (hy : EvalCondition ψ A y) : EvalCondition ψ A (x + y) := fun P hP hA hψ => by
  rw [mul_add]; exact P.add_mem _ _ (hx P hP hA hψ) (hy P hP hA hψ)

theorem evalCondition_2 {ψ r : M.K} {A : Subalgebra M.O M.K} (hr : r ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) :
    EvalCondition ψ A (ψ⁻¹ * r) := fun P hP _ hψ => by
  have h0 : ψ ≠ 0 := fun h => hψ (h ▸ P.zero_mem)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]; exact bMemP_3 hP hψ hr

def S (A : Subalgebra M.O M.K) (ψ : M.K) : Subalgebra M.O (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) where
  carrier := {b | ∃ a ∈ A, EvalCondition ψ A (b.1 - a)}
  mul_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a * a', A.mul_mem ha ha', fun P hP hA hψ => ?_⟩
    have e : ψ * ((b * b').1 - a * a') = b.1 * (ψ * (b'.1 - a')) + a' * (ψ * (b.1 - a)) := by
      simp only [Subalgebra.coe_mul]; ring
    rw [e]
    exact P.add_mem _ _ (P.mul_mem _ _ (bMemP_3 hP hψ b.2) (hb' P hP hA hψ))
      (P.mul_mem _ _ (hA ha') (hb P hP hA hψ))
  add_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a + a', A.add_mem ha ha', ?_⟩
    have e : (b + b').1 - (a + a') = (b.1 - a) + (b'.1 - a') := by
      simp only [Subalgebra.coe_add]; ring
    rw [e]; exact evalCondition_6 hb hb'
  algebraMap_mem' c := by
    refine ⟨algebraMap M.O M.K c, A.algebraMap_mem c, fun P _ _ _ => ?_⟩
    rw [Subalgebra.coe_algebraMap, sub_self, mul_zero]
    exact P.zero_mem

theorem detDistinct (ψ : M.K) : ψ⁻¹ ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹ := by
  show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
  exact isIntegral_algebraMap (x := (⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
    Algebra.adjoin M.F {ψ⁻¹}))

abbrev I (ψ : M.K) : Ideal (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) := Ideal.span {⟨ψ⁻¹, detDistinct ψ⟩}

theorem submoduleIffCoeffMembership {A : Subalgebra M.O M.K} {ψ : M.K} {b : existsCharZeroIsAlgClosed_2 M.F ψ⁻¹} :
    b ∈ S A ψ ↔ ∃ a ∈ A, EvalCondition ψ A (b.1 - a) := Iff.rfl

theorem bMembership_3 {A : Subalgebra M.O M.K} {ψ : M.K} {b : existsCharZeroIsAlgClosed_2 M.F ψ⁻¹} (hb : b ∈ I ψ) :
    b ∈ S A ψ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨0, A.zero_mem, ?_⟩
  rw [sub_zero, Subalgebra.coe_mul, mul_comm]
  exact evalCondition_2 r.2

end transcendentalIsAlgebraic_2

theorem transcendentalIsAlgebraic_2 : GenerateFilterConditionCondition := by
  intro iSupConstZero aevalSubalgebraCoe_3 hOrdNonneg leMaxRight hArithmetic_3 functionInProof M ι _ Γ Q A ψ hA hinj hψ a ha
  have hψ' : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  let R := existsCharZeroIsAlgClosed_2 M.F ψ⁻¹
  let E := R ⧸ transcendentalIsAlgebraic_2.I ψ
  have hfin : FiniteDimensional M.F E := by
    have hK := (iSupConstZero M.F M.K M.function.1).1 _ hψ'
    have hr := ((aevalSubalgebraCoe_3 M.F M.K M.function.1) _ hψ').2.2.2.2
    have hpos : 0 < Module.finrank M.F (Quot (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule
        ((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) := by
      rw [hr]; exact Module.finrank_pos
    have := Module.finite_of_finrank_pos hpos
    let f : (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule →ₗ[M.F] E :=
      (Ideal.Quotient.mkₐ M.F (transcendentalIsAlgebraic_2.I ψ)).toLinearMap ∘ₗ
        { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hf : ((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
        (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule ≤ LinearMap.ker f := by
      rintro ⟨x, hx⟩ h
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp h
      simp only [LinearMap.mem_ker, f, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_span_singleton'.mpr ⟨(⟨z, hz⟩ : existsCharZeroIsAlgClosed_2 M.F ψ⁻¹), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul]
      rw [mul_comm]; exact hzx
    refine Module.Finite.of_surjective (Submodule.liftQ _ f hf) ?_
    intro e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    exact ⟨Submodule.Quotient.mk ⟨b.1, b.2⟩, rfl⟩
  let C : ι → Subalgebra M.O E := fun i =>
    (transcendentalIsAlgebraic_2.S (A i) ψ).map (Ideal.Quotient.mkₐ M.O (transcendentalIsAlgebraic_2.I ψ))
  have hback : ∀ i (b : existsCharZeroIsAlgClosed_2 M.F ψ⁻¹), Ideal.Quotient.mk (transcendentalIsAlgebraic_2.I ψ) b ∈ C i →
      b ∈ transcendentalIsAlgebraic_2.S (A i) ψ := by
    intro i b hb
    obtain ⟨s, hs, hsbImpl⟩ := Subalgebra.mem_map.mp hb
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hsbImpl
    have h1 := Subalgebra.sub_mem _ hs (transcendentalIsAlgebraic_2.bMembership_3 (A := A i) hsbImpl)
    rwa [sub_sub_cancel] at h1
  have hspanImpl : ∀ i (e : E), ∃ c : M.O, c ≠ 0 ∧ c • e ∈ C i := by
    intro i e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨c, hc, a', ha', hvImpl⟩ := (hArithmetic_3 M (Γ i) (Q i) (A i) ψ (hA i) hψ).1 b.1 b.2
    refine ⟨c, hc, Subalgebra.mem_map.mpr ⟨c • b, transcendentalIsAlgebraic_2.submoduleIffCoeffMembership.mpr ⟨a', ha', ?_⟩, ?_⟩⟩
    · rw [Subalgebra.coe_smul]; exact hvImpl
    · exact map_smul (Ideal.Quotient.mkₐ M.O (transcendentalIsAlgebraic_2.I ψ)) c b
  have pairInProof_27 : Pairwise fun i j => C i ⊔ C j = ⊤ := by
    intro i j hij
    by_contra hNeInProof
    obtain ⟨Ω, _, χ, w, hχ, hD, hm⟩ := leMaxRight M.O M.F E (C i ⊔ C j)
      (fun e => (hspanImpl i e).imp fun c hc => ⟨hc.1, le_sup_left (a := C i) hc.2⟩) hNeInProof
    apply hij; apply hinj
    refine functionInProof M (Γ i) (Γ j) (Q i) (Q j) (A i) (A j) ψ Ω (χ.comp (Ideal.Quotient.mk _)) w
      (hA i) (hA j) hψ (hχ.comp Ideal.Quotient.mk_surjective) ?_ ?_ ?_ ?_
    · intro b hb
      have : b = ⟨ψ⁻¹, transcendentalIsAlgebraic_2.detDistinct ψ⟩ := Subtype.ext hb
      subst this
      show χ (Ideal.Quotient.mk _ _) = 0
      have h0 : Ideal.Quotient.mk (transcendentalIsAlgebraic_2.I ψ) ⟨ψ⁻¹, transcendentalIsAlgebraic_2.detDistinct ψ⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, map_zero]
    · intro b c hc hb
      have : b = algebraMap M.O (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) c :=
        Subtype.ext (by rw [hb, Subalgebra.coe_algebraMap])
      subst this
      rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap]; exact hm c hc
    · intro b a' ha' hvImpl
      exact hD _ (le_sup_left (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, transcendentalIsAlgebraic_2.submoduleIffCoeffMembership.mpr ⟨a', ha', hvImpl⟩, rfl⟩))
    · intro b a' ha' hvImpl
      exact hD _ (le_sup_right (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, transcendentalIsAlgebraic_2.submoduleIffCoeffMembership.mpr ⟨a', ha', hvImpl⟩, rfl⟩))
  choose c hc hca using ha
  choose b hb hvImpl _ using fun i =>
    (hArithmetic_3 M (Γ i) (Q i) (A i) ψ (hA i) hψ).2 (a i) (c i) 0 (hc i) (hca i)
  obtain ⟨e, he⟩ := hOrdNonneg M.O M.F E ι C hspanImpl pairInProof_27
    (fun i => Ideal.Quotient.mk (transcendentalIsAlgebraic_2.I ψ) ⟨b i, hb i⟩)
  obtain ⟨b0Impl, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨b0Impl.1, b0Impl.2, fun i => ?_⟩
  have h1 := hback i (b0Impl - ⟨b i, hb i⟩) (by rw [map_sub]; exact he i)
  obtain ⟨a', ha', hv'⟩ := transcendentalIsAlgebraic_2.submoduleIffCoeffMembership.mp h1
  refine ⟨a', ha', ?_⟩
  have h2 := transcendentalIsAlgebraic_2.evalCondition_6 hv' (hvImpl i)
  convert h2 using 1
  rw [AddSubgroupClass.coe_sub]; ring

end Arithmetic.SmoothCurve
