import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace hCompOver

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def detLog (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, hsfImpl⟩ ⟨t, ht, ht1Impl, eqnCutSubIff⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, ht1Impl, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem hsfImpl eqnCutSubIff
  add_mem' := by
    rintro f g ⟨s, hs, hs1, hsfImpl⟩ ⟨t, ht, ht1Impl, eqnCutSubIff⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, ht1Impl, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht hsfImpl) (R.mul_mem hs eqnCutSubIff)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem detLogIffSubring {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ detLog R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem fNeZero_3 {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem bLeDetLog (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ detLog R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem detDistinct {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ detLog R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (fNeZero_3 h)]; exact R.one_mem⟩

theorem logHeightLeFinrank_4 {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ detLog R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, hsfImpl⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR hsfImpl)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end hCompOver

theorem hCompOver : FilterConditionCondition_22 := by
  intro hFieldIdentity interInProof_3 hComp hCompInProof_22 hCompInProof_24 schemeInProof_23 M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.gEqInl
  have hOW : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, hcWImpl⟩ := M.atlas.cover W hOW
  have hcVImpl : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (hcWImpl hx)
  obtain ⟨⟨B, hB, hBaff⟩, u, hu, hu1, hHBaff⟩ := schemeInProof_23 M Γ c hc hcVImpl
  set A := hCompOver.detLog c.1 W with hA
  have hProjectiveVarietiesBound : ∀ {f}, f ∈ A → f ∈ W := fun hf => hCompOver.logHeightLeFinrank_4 hcWImpl hf
  have hCNotMemAdjoin : c.1 ≤ A := hCompOver.bLeDetLog c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f hfVImpl ⟨s, hs, hs1, hsfImpl⟩
    have hρ : Γ.ρ ⟨_, hcVImpl hsfImpl⟩ = 0 := by
      have e : (⟨_, hcVImpl hsfImpl⟩ : Γ.V) = ⟨s, hcVImpl hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, hfVImpl⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := hHBaff ⟨_, hcVImpl hsfImpl⟩ hsfImpl hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have hValueNeZero_16 : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ hValueNeZero_16
        have heImpl : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at heImpl ⊢
        linear_combination heImpl
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f hfVImpl h
      refine step f hfVImpl (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) hfVImpl
  refine ⟨A, ⟨hQ, fun f hf => hWV (hProjectiveVarietiesBound hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (hProjectiveVarietiesBound hf)
    · intro hq
      have hIsCoprimeEqOfMulLeftRight : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (hcWImpl hg)
      obtain ⟨-, -, hloc⟩ := hFieldIdentity Γ.L B.toSubring hBaff.isDedekindDomainInProof hBaff.fraction
      obtain ⟨s', hs', hgInProof_2, hHsInProof_10⟩ := (hloc Q hIsCoprimeEqOfMulLeftRight).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := hHsInProof_10
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 hgInProof_2
      have hs0 : s.1 ≠ 0 := hCompOver.fNeZero_3 hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (hProjectiveVarietiesBound hfA)⟩, hfA, ?_⟩
      have hFinitePlaceIdentity_2 : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at hgInProof_2; exact zero_ne_one hgInProof_2
      apply mul_left_cancel₀ hFinitePlaceIdentity_2
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have hWfImpl : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, hsfImpl⟩ := hf
    refine ⟨s * f.1, hsfImpl, by rw [map_mul, hs1, hWfImpl, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (hCompOver.fNeZero_3 hWfImpl), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (interInProof_3 M.O M.K c.1 c.2 (M.atlas.chartImpl c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion hCNotMemAdjoin).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, hCompOver.detDistinct y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (hCompOver.fNeZero_3 y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, heightLeFinrank⟩ := z.2
          refine ⟨(⟨_, heightLeFinrank⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f hfVImpl a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f hfVImpl ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨haffine, -, hmem⟩ := hCompInProof_22 M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, hagImpl⟩ ⟨b, hb, tendstoInProof_16⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem hagImpl b) (A.smul_mem tendstoInProof_16 a)
        mul_mem' := by
          rintro g h ⟨a, ha, hagImpl⟩ ⟨b, hb, tendstoInProof_16⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem hagImpl tendstoInProof_16
        neg_mem' := by
          rintro g ⟨a, ha, hagImpl⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem hagImpl⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, hagImpl⟩ := (hmem g).1 hg
      exact ⟨a, ha, hCNotMemAdjoin hagImpl⟩
    obtain ⟨hov, -, -⟩ :=
      hFieldIdentity M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring haffine.isDedekindDomainInProof haffine.fraction
    have hfC : f ∈ C := by
      refine hov C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, hCNotMemAdjoin, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, hsfImpl⟩ := hf
    exact ⟨s, hs, hCompOver.fNeZero_3 hs1, hCompOver.detDistinct hs hs1, hsfImpl⟩

end Arithmetic.SmoothCurve
