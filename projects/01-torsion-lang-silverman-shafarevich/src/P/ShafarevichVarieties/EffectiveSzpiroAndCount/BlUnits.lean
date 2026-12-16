import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.GeneralLinearGroupScalar
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial NumberField IsDedekindDomain
namespace SubgroupEqDivIffTheory
variable {n : ℕ}
theorem castInProof_11 {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : IsSmoothForm F) : IsSmoothForm (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem mulIdentity_596 {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {K : Type} [Field K]
include constantCoeffEqAdd
theorem gramEqDet (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [mulIdentity_596, (constantCoeffEqAdd n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : MvPolynomialSubtypeCondition O G) : MvPolynomialSubtypeCondition O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := SubgroupEqDivIffTheory.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((constantCoeffEqAdd n O F).2.2.2.2.2.1 K O.subtype).1, e],
    castInProof_11 ((O.valuation_eq_one_iff a₀).2 v) ((constantCoeffEqAdd n O F).2.2.2.2.1 m₀ s)⟩
end SubgroupEqDivIffTheory

theorem smoothHypersurfacesSzpiro : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroValuationSubringCondition → NumberFieldExpCondition → MaxCandidateOrderCondition → NumberFieldFinrankCondition_6 → SzpiroImpl := by
  classical
  intro el constantCoeffEqAdd gi ilImpl sh existsCastSubmatrix measureInProof_2 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := existsCastSubmatrix n r
  obtain ⟨c₂, g2⟩ := existsCastSubmatrix 1 r
  obtain ⟨c, hc⟩ := measureInProof_2 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF grImpl => ?_⟩
  obtain ⟨P0, D1, memOfValuationLeOne⟩ := SubgroupEqDivIffTheory.idealEqLog S
  obtain ⟨i1Impl, i2Impl⟩ := ilImpl.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (ilImpl.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := i1Impl O
      · exact ValuationSubring.mem_top _
      · exact (i2Impl S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (SubgroupEqDivIffTheory.cardGt_5 q)
  have powEqMul_8 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (constantCoeffEqAdd n K F).1]
  have smImpl : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := grImpl v₀ n0
    rw [SubgroupEqDivIffTheory.gramEqDet constantCoeffEqAdd F a α g γ, ← q]
    exact SubgroupEqDivIffTheory.castInProof_11 (Units.isUnit _) ((constantCoeffEqAdd n K _).2.2.2.2.1 _ (((constantCoeffEqAdd n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, nlImpl⟩ := e.ne K F d0 hF (powEqMul_8 ▸ smImpl 1 1)
  obtain ⟨S₀, h₀⟩ := SubgroupEqDivIffTheory.existsMvPolynomialAeval (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → MvPolynomialSubtypeCondition (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := grImpl v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [powEqMul_8]
      exact (gi n d e K _ F hF (SubgroupEqDivIffTheory.mvPolynomialIdentity _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, SubgroupEqDivIffTheory.mvPolynomialIdentity _ nlImpl k.1 k.2.1⟩
  choose a g oneMemPow powBoundInProof using ch
  obtain ⟨s, hs⟩ := SubgroupEqDivIffTheory.submoduleMemSubring K
  obtain ⟨γ, b, b0Impl, fromBlocksIdentity, hb⟩ := g1 K hr S₀ g fun v m => (oneMemPow v m).2
  obtain ⟨γ', b', hValuePos_42, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (oneMemPow v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((constantCoeffEqAdd n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos b0Impl hValuePos_42) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := i1Impl O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        SubgroupEqDivIffTheory.mvPolynomialIdentity _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (smImpl α γ)).imp fun _ => t _⟩
    obtain ⟨u, wittVector⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ o
    obtain ⟨u1, primrecGtUnpair⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [SubgroupEqDivIffTheory.gramEqDet constantCoeffEqAdd F (a v) α (g v) γ]
    refine SubgroupEqDivIffTheory.move constantCoeffEqAdd _ (SubgroupEqDivIffTheory.mvPolynomialIdentity _ (Units.ne_zero _) (mm _ w.1) (SubgroupEqDivIffTheory.addIdentity_21 _ primrecGtUnpair (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (powBoundInProof v fun m => i2Impl S v m wittVector)
    rw [mul_inv_rev, inv_inv]
    exact SubgroupEqDivIffTheory.addIdentity_21 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, H3Impl⟩ := SubgroupEqDivIffTheory.ackBound c D1 b0Impl hValuePos_42 P0 fromBlocksIdentity bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [SubgroupEqDivIffTheory.mulIdentity_596, (constantCoeffEqAdd n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← memOfValuationLeOne]
  exact y.trans (mul_le_mul_of_nonneg_left H3Impl r.cast_nonneg)

end SmoothHypersurfaces
