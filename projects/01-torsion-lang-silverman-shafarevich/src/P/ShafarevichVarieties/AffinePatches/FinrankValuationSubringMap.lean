import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.SmoothHypersurfacesLam
import P.ShafarevichVarieties.JacobianCriterion.Ext2
import P.ShafarevichVarieties.ComputableSearch.IntegralClosurePiApplyEqSumUniv
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties
open InjectiveOfMapAlgebraMapZeroExistTheory SkolemExistsIntegralMultiplesTheory

theorem SkolemExistsIntegralMultiplesTheory.sMemEval (o : CramerGeneratesSolutionsGlobalData) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → AddSubmonoidSubmoduleCarrier N A) (fa : IsHomogeneousGenCondition n d a b (toAffinePoint (algebraMap A K) G)) (sp : IndexMatrixCondition (gen (toAffinePoint (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        CondSuccCondition n a b O (φ w * z) (inrBound (gen (toAffinePoint φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have bbImpl : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), toAffinePoint g (toAffinePoint f G) = toAffinePoint (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      subringInProof_3 (gen (toAffinePoint φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (toAffinePoint φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.hMap_13 N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, e3Impl, e4⟩ := detLog A T f
  have argInProof : e.comp j = algebraMap A K := RingHom.ext e3Impl
  obtain ⟨-, -, eeImpl, γ, can⟩ := t A' e (toAffinePoint j G) e1 e2 (by rw [bbImpl, argInProof])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 e3Impl fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have mulIdentity_23 : Function.Injective j := fun x y h => inj (by rw [← e3Impl, ← e3Impl, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (eeImpl + a * (n + 1) + b) := fun q => IsHomogeneous.of_map mulIdentity_23 (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → IsHomogeneousEvalCondition n a b eeImpl (gen (toAffinePoint φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu hvImpl
    obtain ⟨ψ, hψ⟩ := e4 L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (toAffinePoint j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b eeImpl γ can
    rw [← ((o.gen N A' J (toAffinePoint j G)).2.2.2 L ψ).1, bbImpl] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 hvImpl) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.hYEqZero N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => eeImpl + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have hcovInProof := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have toXInProof := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := toXInProof.2 k ψ x hcovInProof.1 hcovInProof.2
      obtain ⟨l, S, h⟩ := ((o.globalInProof_5 N n a b eeImpl K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 hcovInProof).2 n w ⟨li, s⟩).1 toXInProof.1).1 toXInProof k ψ x hcovInProof).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have i2Impl : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := pts (Ω := AlgebraicClosure K) (fun k _ _ φ => LiftsIffCoeffsSubsetRangeAlgebraTheory.ext (fun x y h => i2Impl (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have h0Impl := h0
  simp only [map_mul, mul_ne_zero_iff] at h0Impl
  have mulBoundInProof := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (toAffinePoint φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨eeImpl, _, ((o.sat N L _).2.2.2.2.2.1 n a b eeImpl _).2 (cn L φ h0Impl.1.1.1 h0Impl.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx inlInProof ⟨i, xiImpl⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      comapIffValuation_5 O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have tendstoGtAtTop : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 h0Impl.1.2))
    have := small (f := χ.comp φ) (O := O') hφ inlInProof (G := Sum.elim G γ₀) tendstoGtAtTop (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((mulBoundInProof L' χ x).1 hx).2 j, map_zero]
      exact tendstoGtAtTop, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, xiImpl, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, inlInProof, le⟩ := ht L φ O l h0Impl.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (mulBoundInProof L' χ x).2 ⟨x0, hx⟩, inlInProof, (comapIffValuation_5 O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem finrankValuationSubringMap : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_124 := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.existsIdealIsPrime (elimInr_3 s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → ArithmeticActionMvPolynomial n d a b (elimInrMonomial y) → (∀ α, DerivationMvPolynomialCondition H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, CondSuccCondition n a b O (D : L) (colLeSpan d (elimInrMonomial y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, injectiveIdentity, p1, p2⟩ := algebraMapIdentity x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : elimInr_3 s N d → L), (∀ P : MvPolynomial (elimInr_3 s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (elimInr_3 s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : ArithmeticActionMvPolynomial n d a b (elimInrMonomial x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.globalInProof_9 s N n d a b A₀ K (elimInrMonomial fun i : elimInr_3 s N d => π (X i)) ((o.aevalInProof s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := injectiveIdentity u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← memSupportIffCoeffSum φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← memSupportIffCoeffSum _ _ x x0]
        exact hu L φ h2 h3
      have subringInProof_24 := g.nice
      rw [← evalEqSuccAbove o.valueEqZero_11 (algebraMap A₀ K) (fun i => π (X i)) x x0] at subringInProof_24
      obtain ⟨w, finsuppStrictBound, hw⟩ := sMemEval o _ subringInProof_24.1 subringInProof_24.2.1
      obtain ⟨P, rfl⟩ := injectiveIdentity w
      obtain ⟨c, hc⟩ := valuationLePow P
      obtain ⟨c', hc'⟩ := ackBound c r
      refine ⟨_, c', ne P finsuppStrictBound, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, B1Impl, B2Impl, MatrixDetCondition⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [contDiffAtEqFderiv_2]; exact (hc _ H hH fun i => (h4 i).2 ι).trans B2Impl
      obtain ⟨D, D0Impl, ⟨z, z1Impl, z2Impl⟩, D1⟩ := SmoothHypersurfaces.SpanBoundArithmeticActionCondition.idealEqLog hr (int (fun i => (h4 i).1) P) h2 B1Impl hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, D0Impl, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans B1Impl) r))).trans MatrixDetCondition, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.smoothHypersurfaces_5.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (injectiveIdentity.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z z1Impl)
      rw [evalEqSuccAbove o.valueEqZero_11 φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← z2Impl] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.aevalInProof s N L F).2.2.2.1 d h3.valueEqZero_17).2.2.2
  have := hc L (fun α : elimInr_3 s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties
