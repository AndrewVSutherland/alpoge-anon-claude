import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Matrix PureShimura.L
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : CoeffConstantZeroCondition D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : CoeffConstantZeroCondition E.n}

theorem elimBoundIdentity_10 (φ : ℝ →ₗ[ℚ] ℚ) (a : MatrixMvPolynomialCondition D.n ℝ) (b : MatrixMvPolynomialCondition D'.n ℝ) : φ ∘ elimBound_2 e a b = elimBound_2 e (φ ∘ a) (φ ∘ b) := elimBoundIdentity_5 a b φ
theorem mEqN {n : ℕ} {a b : MatrixMvPolynomialCondition n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def linearMapProd : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition E.n ℚ := (toFunElimBound ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem iffInjIsLocalHom (g : submoduleCompletion e U α G) {a : MatrixMvPolynomialCondition D.n ℚ} {b : MatrixMvPolynomialCondition D'.n ℚ} : elimBound_2 e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (elimBoundIff_2 a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem elimBoundIffSubmodule (g : submoduleCompletion e U α G) {a : MatrixMvPolynomialCondition D.n ℝ} {b : MatrixMvPolynomialCondition D'.n ℝ} : elimBound_2 e a b ∈ submoduleInProof_2 G ↔ a ∈ submoduleInProof_2 U ∧ b = matrixInProof_4 α *ᵥ a := by
  simp only [L.toRMemSubmodule, elimBoundIdentity_10, iffInjIsLocalHom g, forall_and, ← matrixIdentity_24]
  exact and_congr_right fun _ => ⟨mEqN, fun q _ => by rw [q]⟩
theorem elimBoundIff_3 (h : SubgroupZModCondition_2 e) {y a : MatrixMvPolynomialCondition D.n ℝ} {y₁ b : MatrixMvPolynomialCondition D'.n ℝ} : elimBound_2 e a b ∈ E.pp (elimBound_2 e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := uEqElimBound e z
    rw [mulVecLin_apply, elimBoundIdentity_2 h, elimBoundIff_2] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨elimBound_2 e u v, elimBoundIdentity_2 h _ _ _ _⟩
theorem elimBoundIffMatrix (h : SubgroupZModCondition_2 e) (g : submoduleCompletion e U α G) {y : MatrixMvPolynomialCondition D.n ℝ} {y₁ : MatrixMvPolynomialCondition D'.n ℝ} : E.SubSubmoduleCondition G (elimBound_2 e y y₁) ↔ D.SubSubmoduleCondition U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ isAdicCompleteIdeal x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (iffInjIsLocalHom g).1 (elimBoundIdentity_2 h x x' _ _ ▸ b _ ((iffInjIsLocalHom g).2 ⟨u, rfl⟩) _ ((iffInjIsLocalHom g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U ∧ ad D'.L ℝ y₁ *ᵥ isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ isAdicCompleteIdeal x) := fun x u => by
      have := c _ ((iffInjIsLocalHom g).2 ⟨u, rfl⟩)
      rwa [elimBoundIdentity_11, elimBoundIdentity_2 h, elimBoundIffSubmodule g] at this
    exact ⟨⟨((elimBoundIff h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((elimBoundIff h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(elimBoundIff h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [inlIdentity_3, inlIdentity_3, elimBoundIdentity_2 h, iffInjIsLocalHom g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [inlIdentity_3, elimBoundIdentity_11, elimBoundIdentity_2 h, elimBoundIffSubmodule g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem canonicalHeights_4 : TypCondition := by
  intro D D' E e h
  have grImpl : ∀ U α, submoduleCompletion e U α (U.map (linearMapProd e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : MatrixMvPolynomialCondition E.n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : MatrixMvPolynomialCondition E.n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (elimBound_2 e a b) = a := elimBoundEqX
  have hp' : ∀ a b, p' (elimBound_2 e a b) = b := elimBoundIdentity
  refine ⟨fun U α => ⟨_, grImpl U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => elimBoundIffSubmodule g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := uEqElimBound e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext elimBoundEqZero)
    have k : ∀ u v, elimBound_2 e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := uEqElimBound e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := uEqElimBound e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (linearMapProd e α) := Submodule.ext fun z => (g z).trans (grImpl U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((elimBoundIff_2 _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [inlIdentity_3]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (elimBoundIffMatrix h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((iffInjIsLocalHom g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := uEqElimBound e z
      obtain ⟨v', w', rfl⟩ := uEqElimBound e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [elimBoundIdentity_2 h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := uEqElimBound e z
      refine L.toRMemSubmodule.2 fun φ => ?_
      rw [elimBoundIdentity_10, Submodule.mem_comap, hp]
      exact L.toRMemSubmodule.1 (l ⟨((elimBoundIffSubmodule g).1 c.1).1, ((elimBoundIff_3 h).1 c.2).1⟩) φ
  · have finrankEqProd := (elimBoundIffMatrix h g).2 ⟨t.1.1, t.2⟩
    refine ⟨finrankEqProd, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (linearMapProd e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (elimBound_2 e a (α *ᵥ a)) *ᵥ elimBound_2 e a' (α *ᵥ a') ∈ V at this
      rwa [elimBoundIdentity_2 h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ submoduleInProof_2 U, ad D'.L ℝ y₁ *ᵥ (matrixInProof_4 α *ᵥ b) = matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := TorCondition.submoduleMembership_21 finrankEqProd ((elimBoundIffSubmodule g).2 ⟨d, rfl⟩)
        rw [elimBoundIdentity_2 h, elimBoundIffSubmodule g] at this
        exact this.2
      have m : elimBound_2 e a (matrixInProof_4 α *ᵥ a) ∈ submoduleInProof_2 V := l ⟨(elimBoundIffSubmodule g).2 ⟨c.1, rfl⟩, (elimBoundIff_3 h).2 ⟨c.2, -(matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (TorCondition.submoduleMembership_21 t.1.1 c.1), mulVecLinApplyMulVecMulVecEq t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.toRMemSubmodule.2 fun φ => ⟨L.toRMemSubmodule.1 c.1 φ, ?_⟩
      have := L.toRMemSubmodule.1 m φ
      rwa [elimBoundIdentity_10, matrixIdentity_24] at this

end PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
