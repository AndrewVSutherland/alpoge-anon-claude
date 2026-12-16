import P.MixedShimuraVarieties.MixedLieSubalgebras.EsToR
import P.MixedShimuraVarieties.LieAlgebraLifts.MemSupportIffCoeffSum
import P.MixedShimuraVarieties.MixedLieSubalgebras.MvPolynomialEqEval
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace OptimalSubvarieties.B.RealDepData
theorem baseVarMemSubgroup (X : RealDepData) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (submoduleAddSubmonoid (g + r)),
    G.card ≤ (Fintype.card (toLexInProof g M)).factorial * (4 * M) ^ Fintype.card (elimAddCases g r M) ∧
      ∀ γ, baseVarInProof γ → ∃ γ' ∈ G, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ subgroupInProof_5 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} := ⟨⟨1, X.baseVarInProof_6⟩⟩
  choose π n H using fun γ : {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} => X.arithmeticActionDistinct_3 (M := M) hM h2 γ.2
  let d : {γ : submoduleAddSubmonoid (g + r) // baseVarInProof γ} → (toLexInProof g M ≃ toLexInProof g M) × (elimAddCases g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := elimAddCases g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.baseVarInProof_3 γ'.2
  refine ⟨γ'.2, (X.subgroupIffBaseVar _).2 ⟨X.baseVarInProof_5 hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, mvPolynomialSubring⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.coeffMembershipIdentity_2 hM h2 hi (X.arithmeticActionMembership γ'.2 hT) (X.arithmeticActionMembership h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← mulEqPow q, ← addEqMul]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, mvPolynomialSubring (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.arithmeticActionIdentity hi γ'.2 hT, inv_mul_cancel, X.arithmeticActionEqEval, ← X.arithmeticActionIdentity hi h hT] at this

open MvPolynomial in
theorem isHomogeneousIffEval (X : RealDepData) (hM : 0 < M) (h2 : 2 ∣ M) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {n : ℕ} {P : MvPolynomial (elimAddCases g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (elimAddCases g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ detEqUniv g r, eval (co M T) P' = 0 ↔ eval (co M (arithmeticActionImpl γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.arithmeticActionDistinct_3 hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [evalIdentity_8]
  refine (evalIff_2 (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end OptimalSubvarieties.B.RealDepData

namespace OptimalSubvarieties.PolynomialBounds
theorem mvPolynomialEqAlgebraMap_4 (l2Impl : TendstoFilterCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (finrankIdentity_2 : N.ArithmeticActionPolynomialIdentity) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    ∃ δ : submoduleAddSubmonoid (g + r), baseVarInProof δ ∧ MixedSiegelBounds.MorGtSubringCondition (arithmeticActionImpl δ.1 T) := by
  obtain ⟨γ, hc⟩ := (finrankIdentity_2 g).1 (rankLeMinpoly T) hT.2
  obtain ⟨a1, a2, -, comapIffValuation, cs, -⟩ := maxLeMaxRightMap g r
  obtain ⟨b, hb⟩ : ∃ b : subringInProof_9 g r ℤ, ∀ i j, |(toR (derivationInProof γ.1) * morGt T + matrixInProof_4 (aevalIdentity_14 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (derivationInProof γ.1) * morGt T) i j), fun i j => by
      simpa [matrixInProof_4, sub_eq_add_neg] using abs_sub_round ((toR (derivationInProof γ.1) * morGt T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (prodEqMul g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((isSymmInProof_2 (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * morGt T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((l2Impl g).2.1 γ).1
  have subIsSymm : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((prodEqMul g r).1 ℚ).1 _).1 ((prodEqMul g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (fromBlocksIdentity_4 ..).symm.trans
      ((congrFun (congrFun (congrArg (submoduleZMod_9 ℚ) e') i) j).trans (fromBlocksIdentity_4 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (fromBlocksIdentity_4 ..).symm.trans
      ((congrFun (congrFun (congrArg (placeValuationIdentity ℚ) e') i) j).trans (fromBlocksIdentity_4 ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (rankLeMinpoly T) hT.2 (morGt T) (ssImpl T) (a1 T hT).2.1).2.2.2.2 _ hγ (aevalIdentity_14 ℚ b) s subIsSymm
  rw [show mvPolynomialEqAeval _ _ _ = T from (a1 T hT).1, ← e, ← (l2Impl _).1, ← (l2Impl _).1] at h4
  obtain ⟨k1Impl, k2Impl, k3, k4, -⟩ := a2 _ hc.1 (toR (derivationInProof γ.1) * morGt T + matrixInProof_4 (aevalIdentity_14 ℚ b)) _ ((a1 T hT).2.1.add (((subIsSymm.map Rat.cast).add
    ((isSymmInProof_2 (matrixInProof_4 (aevalIdentity_14 ℚ b)) (toR (derivationInProof γ.1) * morGt T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨k1Impl, k2Impl.symm ▸ hc, k3.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun k4 i) j)).trans
    ((add_assoc (ssImpl T i j).re (matrixInProof_4 s i j) _).symm.trans (add_right_comm _ _ _))
end OptimalSubvarieties.PolynomialBounds

namespace OptimalSubvarieties.C
theorem tMembership_3 {𝔲 : Sub r} (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) (c : Ox r → toLexInProof g M) : ∃ Z : mvPowerSeries_2 g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ detEqUniv g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.idealMvPowerSeries := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : Ox r => (LinearMap.proj o ∘ₗ subalgebraInProof_163 r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → Ox r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => injectiveInProof_34 (subIsSymm _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (degreeIff_5.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [linearMapCompApplyEq, linearMapCompApplyEq, finsuppIdentity_30, finsuppIdentity_30, show isAdicCompleteIdeal S none = 0 by simp [isAdicCompleteIdeal, inlIdentity, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (finsuppEqPow_2 _ _ _).trans_ne (pow_ne_zero _ (h _))
end OptimalSubvarieties.C
