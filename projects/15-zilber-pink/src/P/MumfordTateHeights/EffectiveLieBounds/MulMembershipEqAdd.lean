import P.MumfordTateHeights.EffectiveLieBounds.MvPolynomialIsHomogeneousCondition2Int
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem detIff : MvPolynomialIsHomogeneousCondition_2 D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem MvPolynomialIsHomogeneousCondition_2.existsCharZeroIsAlgClosed (h : MvPolynomialIsHomogeneousCondition_2 D α) : MvPolynomialIsHomogeneousCondition_2 D (-α) := detIff.2 ⟨h.1, fun i j => ((detIff.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem MvPolynomialIsHomogeneousCondition_2.algebraicIndependentEqZero (h : MvPolynomialIsHomogeneousCondition_2 D α) : MvPolynomialIsHomogeneousCondition_2 D αᵀ := detIff.2 ⟨h.1, fun i j => (detIff.1 h).2 j i⟩
theorem MvPolynomialIsHomogeneousCondition_2.intermediateFieldGt (h : MvPolynomialIsHomogeneousCondition_2 D α) (h' : MvPolynomialIsHomogeneousCondition_2 D β) : MvPolynomialIsHomogeneousCondition_2 D (α - β) := detIff.2 ⟨h.1, fun i j => ((detIff.1 h).2 i j).elim fun z e =>
  ((detIff.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem MvPolynomialIsHomogeneousCondition_2.evalLePow (h : MvPolynomialIsHomogeneousCondition_2 D α) {q : ℕ} (q0 : 0 < q) : MvPolynomialIsHomogeneousCondition_2 (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem MvPolynomialIsHomogeneousCondition_2.mulIdentity_10 (h : MvPolynomialIsHomogeneousCondition_2 D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : MvPolynomialIsHomogeneousCondition_2 D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem matrixInProof_496 (h : 0 < D) : MvPolynomialIsHomogeneousCondition_2 D (0 : Matrix m n ℚ) := detIff.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem matrixInProof_657 [DecidableEq n] (h : 0 < D) : MvPolynomialIsHomogeneousCondition_2 D (1 : Matrix n n ℚ) :=
  detIff.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem mapJCastRingHom : MvPolynomialIsHomogeneousCondition_2 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ MvPolynomialIsHomogeneousCondition_2.int _
theorem mulMembership_17 {D : ℕ} {γ : matrixSymplecticGroup g ℚ} {b : OptimalSubvarieties.subringInProof_9 g r ℚ} {c : subalgebraInProof_3 r ℚ} (h1 : MvPolynomialIsHomogeneousCondition_2 D γ) (h2 : MvPolynomialIsHomogeneousCondition_2 D b) (h3 : MvPolynomialIsHomogeneousCondition_2 D c) :
    MvPolynomialIsHomogeneousCondition_2 (2 * D * D) (mulMembership γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (detIff.1 (h1.mulIdentity_10 p (dvd_mul_left _ _))).2
  have a2 := (detIff.1 (h2.mulIdentity_10 p (dvd_mul_left _ _))).2
  have a3 := (detIff.1 (((h2.algebraicIndependentEqZero.mul mapJCastRingHom).mul h1).existsCharZeroIsAlgClosed.mulIdentity_10 p ⟨2, by ring⟩)).2
  have a4Impl := (detIff.1 ((h3.mulIdentity_10 p (dvd_mul_left _ _)).intermediateFieldGt ((((h2.algebraicIndependentEqZero.mul mapJCastRingHom).mul h2).evalLePow two_pos).mulIdentity_10 p ⟨1, by ring⟩))).2
  have ackBound_2 := (detIff.1 (matrixInProof_657 (n := Fin r) p)).2
  refine detIff.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
  rw [mulMembership, fromBlocksIdentity_4]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, ackBound_2 x y, a4Impl x y, ⟨0, by simp⟩, ⟨0, by simp⟩, ackBound_2 x y]

section
variable (E : Ext) {γ : matrixSymplecticGroup g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : OptimalSubvarieties.subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem mulMembership_2 : mapMatrixIdentity_2 (mulMembership γ b c) := (((E.matrixIdentity_5.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem mulMembershipEqMorGt {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : castToBlocks (mulMembership γ b c) T ∈ detEqUniv g r ∧
    rankLeMinpoly (castToBlocks (mulMembership γ b c) T) = castToBlocks γ (rankLeMinpoly T) ∧ morGt (castToBlocks (mulMembership γ b c) T) = toR γ * morGt T + matrixInProof_4 b ∧
    ssImpl (castToBlocks (mulMembership γ b c) T) = ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) := by
  obtain ⟨m1, -, maxLeMaxRightMap, -⟩ := E.matrixIdentity_5
  obtain ⟨e, s, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have x := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, a4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (rankLeMinpoly T) hT.2).1 (toR γ * morGt T + matrixInProof_4 b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (matrixInProof_4 b) (toR γ * morGt T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, a4Impl⟩
theorem mulMembershipEqAdd (t : ℚ) {a : matrixSymplecticGroup g ℚ} (ha : SubringIsHomogeneousOneData a) (v : OptimalSubvarieties.subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    mulMembership γ b c * analyticAtIdentity t a v S * (mulMembership γ b c)⁻¹ = analyticAtIdentity t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + bkImpl b (γ * v) - (2 : ℚ)⁻¹ • bkImpl b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.matrixIdentity_5.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (mulMembership_2 E hγ b hc).1)]
end
end OptimalSubvarieties.EffectiveLieBounds
