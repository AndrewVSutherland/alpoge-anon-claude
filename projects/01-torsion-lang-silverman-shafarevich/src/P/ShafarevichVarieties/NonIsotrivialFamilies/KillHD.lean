import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.NonIsotrivialFamilies.AlgebraMapEqZero
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

namespace matrixCondition_14

theorem ackMembershipEqAlgebraMap {p : ℕ} {E L : Type} [Field E] [Field L] (f : E →+* L) (τ : Fin p → E) (i : Fin (p + 1)) :
    f (ackMembership τ i) = ackMembership (fun a => f (τ a)) i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact map_one f
  · rfl

theorem rangeEqIdeal (eeImpl : SmoothHypersurfacesCondition) (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (gi : ValuationSubringMvPolynomial_4) (uniformPointsSucc : CharZeroIsAlgebraicCondition) (co : Core) (n d p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hd : 3 ≤ d) (hp : 0 < p) (algebraicIndependentElim : AlgebraicIndependent k τ)
    (ho : F.IsHomogeneous d) (smImpl : IsSmoothForm F)
    (distIdentity_6 : ∀ (D : Derivation k L L) Y, coeffIdentity_6 D F = arithmeticActionImpl Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * ackMembership τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, MvPolynomialSubtypeCondition O (subst (h j).val F) → ∃ (α : Fin p → FilterExpCondition_2 n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * ackMembership τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have hd0Impl : d ≠ 0 := by omega
  obtain ⟨e⟩ := eeImpl n d
  obtain ⟨ext, rep⟩ := (uniformPointsSucc k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have hAlgebraicIndependentIdentity_8 : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := existsBasisDerivation hAlgebraicIndependentIdentity_8 fun y => ((uniformPointsSucc k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (uniformPointsSucc k E).2.1 p τ₀ hAlgebraicIndependentIdentity_8
  have hONonneg_3 : F₀.IsHomogeneous d := IsHomogeneous.of_map inj (by rwa [hF])
  have mp := fun P : MvPolynomial (Fin n) E => (constantCoeffEqAdd n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MvPolynomial (Fin n) E), Over k O → P.IsHomogeneous d →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (val (map (algebraMap E L) P) (e.φ l)) = 1) → MvPolynomialSubtypeCondition (O.comap (algebraMap E L)) P := by
    intro O P hO hP h1 ⟨l, hl⟩
    refine (gi n d e E _ P hP (valuationEqOne_34 (k := k) _ (fun a => ?_) hd0Impl)).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO a
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comapEqOne_3 O _ _ hl
  have hFieldIdentity_3 : IsSmoothForm F₀ := by
    have algebraMapInProof_150 : (d : L) ≠ 0 := by
      rw [← map_natCast (algebraMap k L)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hd0Impl)
    obtain ⟨l, hl⟩ := e.ne L F algebraMapInProof_150 ho smImpl
    obtain ⟨G, hG, hs⟩ := down ⊤ F₀ (fun _ => ValuationSubring.mem_top _) hONonneg_3 (fun _ => ValuationSubring.mem_top _)
      ⟨l, by
        rw [hF]
        exact (valuationEqOne ⊤ _).2 ⟨hl, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩⟩
    rw [← hG]
    exact ((constantCoeffEqAdd n _ G).2.2.2.2.2.1 E _).2.2.2.2 hs
  have hDIdentity : ∀ (D : Derivation k E E) Y, coeffIdentity_6 D F₀ = arithmeticActionImpl Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : coeffIdentity_6 D' F = map (algebraMap E L) (coeffIdentity_6 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((constantCoeffEqAdd n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((constantCoeffEqAdd n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, distIdentity_6 D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co n d p k E J τ₀ δ F₀ h₀ hd hp fg tb hδ hONonneg_3 hFieldIdentity_3 hDIdentity
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have hSubalgebraEqSubmodule : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ hSubalgebraEqSubmodule i
  have e1 : algebraMap E L (s * ackMembership τ₀ i) = algebraMap E L s * ackMembership τ i := by
    rw [map_mul, ackMembershipEqAlgebraMap, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact adjoinEqAeval O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (subst (h₀ j).val F₀) = subst (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (gi n d e L O _ ((constantCoeffEqAdd n L F).2.2.1 (h j).val d ho) (valuationEqOne_34 (k := k) _ hO hd0Impl)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ hO ((constantCoeffEqAdd n E F₀).2.2.1 (h₀ j).val d hONonneg_3) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((subst (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact adjoinEqAeval O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end matrixCondition_14

theorem coreInProof_66 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroIsAlgebraicCondition → Core → AlgebraicIndependentDerivation := by
  intro eeImpl constantCoeffEqAdd gi uniformPointsSucc co n d p k L J _ _ _ _ _ τ F h hd hp algebraicIndependentElim ho smImpl distIdentity_6 gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := matrixCondition_14.algebraMapEqZero_2 (k := k) τ F h
  refine matrixCondition_14.rangeEqIdeal eeImpl constantCoeffEqAdd gi uniformPointsSucc co n d p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hd hp algebraicIndependentElim ho smImpl distIdentity_6 fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((constantCoeffEqAdd n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end SmoothHypersurfaces
