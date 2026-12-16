import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.KillHD
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap3
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.matrixCondition_14 Matrix

namespace ProjectiveVarieties

namespace OverExampleTheory

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), ackMembership τ₀ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, ackMembershipEqAlgebraMap, funext hτ, singleIdentity_2, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem rangeEqIdeal (o : CramerGeneratesSolutionsGlobalData) (co : ValuationSubringOverCondition_9) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra AlgebraicNumbersImpl E] [Algebra AlgebraicNumbersImpl L]
    [Algebra E L] [IsScalarTower AlgebraicNumbersImpl E L] [Finite J] (τ : Fin p → L) (F : LieSubmoduleSubmoduleCondition_2 r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : LieSubmoduleSubmoduleCondition_2 r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField AlgebraicNumbersImpl E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (algebraicIndependentElim : AlgebraicIndependent AlgebraicNumbersImpl τ)
    (smImpl : ArithmeticActionMvPolynomial n' d a₀ b₀ F) (distIdentity_6 : ∀ (D : Derivation AlgebraicNumbersImpl L L) Y, supportMonomial_4 D F = instMulActionInProof Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation AlgebraicNumbersImpl L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over AlgebraicNumbersImpl O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation AlgebraicNumbersImpl L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, MvPolynomialSubtypeCondition (n - (n' + 1)) d O (aevalInProof (h j).val F) → ∃ (α : Fin p → elimInr r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation AlgebraicNumbersImpl L L) b, ∑ a, M b a * D (τ a) = D ((aevalInProof (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O := by
  have uniformPointsSucc := o.smoothHypersurfaces
  have constantCoeffEqAdd := o.aevalInProof
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl E).injective
  obtain ⟨e⟩ := o.globalInProof_3 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (uniformPointsSucc AlgebraicNumbersImpl L).2.2 E
  have kill : ∀ D : Derivation AlgebraicNumbersImpl E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have hAlgebraicIndependentIdentity_8 : AlgebraicIndependent AlgebraicNumbersImpl τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom AlgebraicNumbersImpl E L) (by
    have : (IsScalarTower.toAlgHom AlgebraicNumbersImpl E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis AlgebraicNumbersImpl τ₀ := existsBasisDerivation hAlgebraicIndependentIdentity_8 fun y => ((uniformPointsSucc AlgebraicNumbersImpl E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (uniformPointsSucc AlgebraicNumbersImpl E).2.1 p τ₀ hAlgebraicIndependentIdentity_8
  have hFieldIdentity_3 : ArithmeticActionMvPolynomial n' d a₀ b₀ F₀ := ((o.globalInProof r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : LieSubmoduleSubmoduleCondition_2 r n E => (constantCoeffEqAdd r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : LieSubmoduleSubmoduleCondition_2 r n E), SupportElimInrCondition d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (mvPolynomialElimInr_2 (map (algebraMap E L) P) (e.φ l)) = 1) → MvPolynomialSubtypeCondition (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comapEqOne_3 O _ _ hl
  have hDIdentity : ∀ (D : Derivation AlgebraicNumbersImpl E E) Y, supportMonomial_4 D F₀ = instMulActionInProof Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : supportMonomial_4 D' F = map (algebraMap E L) (supportMonomial_4 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((constantCoeffEqAdd r n L F).2.2.2.2.2.2.2.2.2 AlgebraicNumbersImpl D').1, coeff_map, ((constantCoeffEqAdd r n E F₀).2.2.2.2.2.2.2.2.2 AlgebraicNumbersImpl D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, distIdentity_6 D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ hFieldIdentity_3 hDIdentity J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have hSubalgebraEqSubmodule : Over AlgebraicNumbersImpl (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', z1Impl, z2Impl⟩, H2⟩ := H _ hSubalgebraEqSubmodule
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ z1Impl z2Impl).1, fun D b => ?_, (push _ O hτ z1Impl z2Impl).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (aevalInProof (h₀ j).val F₀) = aevalInProof (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((constantCoeffEqAdd r n L F).2.2.2.1 d smImpl.valueEqZero_17).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', z1Impl, z2Impl⟩ := H2 j (down O _ (((constantCoeffEqAdd r n E F₀).2.2.2.1 d hFieldIdentity_3.valueEqZero_17).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ z1Impl z2Impl).1, fun D b => ?_, (push _ O hτ z1Impl z2Impl).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end OverExampleTheory

theorem distIdentityGenMap : CramerGeneratesSolutionsGlobalData → ValuationSubringOverCondition_9 → CharZeroIsAlgClosedCondition_53 := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp algebraicIndependentElim smImpl distIdentity_6 gen
  obtain ⟨_⟩ := OverExampleTheory.supIdentity L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := LieValuationPrimesCondition.algebraMapEqZero_2 (k := AlgebraicNumbersImpl) τ F h
  obtain ⟨m, π, hAlgebraMapNeZero_2, H⟩ := OverExampleTheory.rangeEqIdeal o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (OverExampleTheory.adjoinEqTop AlgebraicNumbersImpl algebraicIndependentElim) smImpl
    (fun D Y e a => by
      obtain ⟨D', q⟩ := OverExampleTheory.transitionMapImpl AlgebraicNumbersImpl D
      exact (q _).symm.trans (distIdentity_6 D' Y (Eq.trans (by simp only [supportMonomial_4, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := OverExampleTheory.transitionMapImpl AlgebraicNumbersImpl D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.aevalInProof r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, hAlgebraMapNeZero_2, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', z1Impl, z2Impl, powMemAddSubmonoid⟩, H2⟩ := H O (OverExampleTheory.elimBound_3 AlgebraicNumbersImpl hO)
  refine ⟨⟨z, M, M', z1Impl, fun D b => ?_, powMemAddSubmonoid⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := OverExampleTheory.up AlgebraicNumbersImpl o.smoothHypersurfaces D
    simpa only [q] using z2Impl D' b
  · obtain ⟨α, M, M', z1Impl, z2Impl, powMemAddSubmonoid⟩ := H2 j hj
    refine ⟨α, M, M', z1Impl, fun D b => ?_, powMemAddSubmonoid⟩
    obtain ⟨D', q⟩ := OverExampleTheory.up AlgebraicNumbersImpl o.smoothHypersurfaces D
    simpa only [q] using z2Impl D' b

end ProjectiveVarieties
