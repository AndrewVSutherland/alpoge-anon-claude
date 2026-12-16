import P.PureShimuraVarieties.LieLattices.Std
import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
theorem aevalEqZero_16 (base : SubringBaseCondition) (alg : CharZeroFamCondition) (fpImpl : TorCondition) (lv : F.CanonicalHeightsImpl) (fkImpl : F.IsCompactRelBoundCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) : CharZeroSubmoduleCondition_2 := by
  intro D M K _ _ M0 notBallCountable W hW b a ha
  have p3Impl : 0 < 3 * M := by omega
  have natDegreeBound := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) p3Impl natDegreeBound
  obtain ⟨⟨U₀, c1, c2, c3Impl⟩, -⟩ := oneLtLog D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.cenImpl U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => notBallCountable a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (c3Impl _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 p3Impl natDegreeBound hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, b2Impl, ⟨y, y1Impl, y2⟩, b4Impl, -, phiInProof, phiInProof_2⟩ := fpImpl D _ _ θ 𝒯 p3Impl natDegreeBound hb _ X
  obtain ⟨_, -, z, z1Impl, -⟩ := b4Impl y y1Impl y2
  obtain ⟨t1, t2⟩ := phiInProof z z1Impl
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 b2Impl, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := b4Impl x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s y1Impl).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (fkImpl D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show arithmeticAction 1 x = idealIdentity ℝ 1 *ᵥ x from rfl, idealIdentityEqOne, one_mulVec]⟩
  have top := ((dimInProof_2 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show arithmeticAction γ x ∈ D.submoduleSubmodule ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, yMemSubmodule⟩)
    have q : idealIdentity ℝ γ⁻¹ *ᵥ idealIdentity ℝ γ *ᵥ x' = idealIdentity ℝ γ⁻¹ *ᵥ idealIdentity ℝ γ *ᵥ x := congrArg (idealIdentity ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (idealIdentityIdentity γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := phiInProof_2 (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : FlipCondition D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨q1Impl, q2Impl⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨q1Impl, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (q2Impl s t)⟩) a ha) ha)

end PureShimura.ChevalleyGroups.Decompositions
