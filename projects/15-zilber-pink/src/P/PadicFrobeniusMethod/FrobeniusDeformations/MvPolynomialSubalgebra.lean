import P.PadicFrobeniusMethod.FrobeniusDeformations.OfMulEqOneRightCoprime
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.RedFrame
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
open SubgroupZModCondition (isAlgebraicIff)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N N' d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N}
  {P P' Q Q' : Pt e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : FlipCondition e.s.N A}
theorem mvPolynomialTop_4 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) LieSubtypeCondition := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (k.depGt ((mvPolynomialInProof_252 aut).depGt (mvPolynomialInProof_252 ChevalleyGroups.genSubmoduleSubalgebra))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := subringInProof_56 (e := e) κ.elimBound l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.valuationLtOne κ.pW).starIdentity
  have w := u _ o
  have w' := u ℂ (subringInProof_56 κ.elimBound l j fun _ => trivial)
  rw [(v _ ⊤ (subringInProof_56 κ.elimBound l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (subringInProof_56 κ.elimBound l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (isUnitOneDiagonal (Λ := ⊤)).1
  have q : ∀ {δ : FlipCondition e.s.N ℤ} {k k₀ : FlipCondition e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (aevalIdentity_7 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, supLeMaxBoundMem j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (supLeMaxBoundMem j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact gIdentity_2 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
variable (leRflUnit : IsLocalRingSubalgebraCondition e)
include leRflUnit
end submoduleSubmonoidEnd
theorem mvPolynomialSubalgebra (κ : submoduleSubmonoidEnd e) (natIdealIdentity : redFrame (rfl : MvPolynomialTopCondition_11 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (s : 𝔞.mvPolynomialInProof_2 P Q) {g} (u : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) :
    ∃ 𝔟 : AdImpl r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.mvPolynomialInProof_2 (P.finrankIdentity g) (Q.finrankIdentity g) := by
  have w : ∀ h G, e.Wf ⊤ 𝔞.b h G → e.Wf ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (mulIdentity_704 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, frameInProof P h 𝔞.b → frameInProof (P.finrankIdentity g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (natIdealIdentity.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (mulIdentity_704 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, continuousLinearMapInProof, subgroupInProof_2, z, k, z', k', decayLog, liftExistsNatGe, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', finrankIdentity_5 t g, finrankIdentity_5 t' g, g1, g2, continuousLinearMapInProof, subgroupInProof_2, z, k, z', k', decayLog, liftExistsNatGe, ⟨T.1, finrankIdentity_44 T.2 g⟩,
    ⟨T'.1, (mulIdentity_704 κ u N).symm ▸ finrankIdentity_44 T'.2 g⟩, l⟩
end PureShimura.PadicFrobenius.X
