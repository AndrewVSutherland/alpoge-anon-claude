import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.CoeffMulXIsHomogeneous

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.IsHomogeneousXPowAddSuccSubOneTheory
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem aevalEqSubring {n d : ℕ} {J : Type} [Fintype J] (o : CramerGeneratesSolutionsGlobalData) {G : J → AddSubmonoidSubmoduleCarrier N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : IsPointInProof G l S x D) : (∀ j, aeval x (G j) = 0) ∧ subringInProof_3 (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.specIdentity.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.specIdentity.1, z⟩⟩

theorem mulMemOfReal [CharZero E] (fr : GenValuationSubringCondition) (fb : GenUniformBoundsCondition) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → AddSubmonoidSubmoduleCarrier N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (b0Impl : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : IsPointInProof G l S x D) (P' : IsPointInProof G' l' S' x' D') (s : SubringGenCondition_2 (N - (n + 1)) G) (c : IsHomogeneousEvalCondition n a b e (gen G) γ)
    (c' : IsHomogeneousEvalCondition n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, UniformBounds.BoundedByJacobianPower D' O m g 1 → UniformBounds.BoundedByJacobianPower D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : AddSubmonoidSubmoduleCarrier N E,
      f'.IsHomogeneous (b * t) → ∃ f : AddSubmonoidSubmoduleCarrier N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (gam γ l S) / aeval x' (gam γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 b0Impl s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end ProjectiveVarieties.IsHomogeneousXPowAddSuccSubOneTheory

theorem ProjectiveVarieties.letIAlgebraMapMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → DerivationIsHomogeneousCondition → GenValuationSubringCondition → GenUniformBoundsCondition → CoeffFrameCondition := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 b0Impl g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, smImpl, e, γ, c⟩ := g.nice.1
  obtain ⟨h', subgroupZMod_6, e', γ', c'⟩ := g'.nice.1
  obtain ⟨z1Impl, oneMemPow⟩ := IsHomogeneousXPowAddSuccSubOneTheory.aevalEqSubring o h P
  obtain ⟨z2Impl, powBoundInProof⟩ := IsHomogeneousXPowAddSuccSubOneTheory.aevalEqSubring o h' P'
  have n1 : aeval x (gam γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c oneMemPow P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have n2Impl : aeval x' (gam γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' powBoundInProof P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, j0Impl, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, UniformBounds.BoundedByJacobianPower D' O m g 1 → UniformBounds.BoundedByJacobianPower D O m (g * j ^ m) 1) ∧ ∀ O m g, UniformBounds.BoundedByJacobianPower D O m g 1 → UniformBounds.BoundedByJacobianPower D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨j0Impl, hj⟩ := (u.vEqZero E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, j0Impl, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, IsHomogeneousXPowAddSuccSubOneTheory.comapIffValuation_5 O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, IsHomogeneousXPowAddSuccSubOneTheory.comapIffValuation_5 O ((eq_inv_mul_iff_mul_eq₀ j0Impl).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := IsHomogeneousXPowAddSuccSubOneTheory.mulMemOfReal fr fb a0 b0Impl h h' P P' smImpl c c' j hj
  obtain ⟨k₂, H₂⟩ := IsHomogeneousXPowAddSuccSubOneTheory.mulMemOfReal fr fb a0 b0Impl h' h P' P subgroupZMod_6 c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.valueEqZero_11 s N d).1
  have cf : ∀ (F : LieSubmoduleSubmoduleCondition_2 s N E) β α, (valueEqZero_11 d (supportMonomial_4 δ F) β).coeff α = δ ((valueEqZero_11 d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact IsHomogeneousXPowAddSuccSubOneTheory.co δ F _
  obtain ⟨D₁, hPowBound_73⟩ := ((o.smoothHypersurfaces k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := IsHomogeneousXPowAddSuccSubOneTheory.aevalEqU hPowBound_73 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ tangent (gen (valueEqZero_11 d F)) (algebraMap E R) x := ((((o.gen N E _ (valueEqZero_11 d F)).1 R _ x).2 oneMemPow).1 _).2 fun β => by
      have := IsHomogeneousXPowAddSuccSubOneTheory.aevalEqPolynomial hD x (valueEqZero_11 d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [z1Impl, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x oneMemPow.1 oneMemPow.2
    rw [← sp] at t
    refine IsHomogeneousXPowAddSuccSubOneTheory.evalGt w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) b0Impl
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [IsHomogeneousXPowAddSuccSubOneTheory.fderivIdentity] at H₄
  obtain ⟨μ, hμ⟩ := IsHomogeneousXPowAddSuccSubOneTheory.sMemEval hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ j0Impl) n1) n2Impl))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.specIdentity.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.specIdentity.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (IsHomogeneousXPowAddSuccSubOneTheory.hom (cf F' β) (h' β))))).2
        (IsHomogeneousXPowAddSuccSubOneTheory.algebraMapMemEval hD x' (h' β) (cf F' β) (z2Impl β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
