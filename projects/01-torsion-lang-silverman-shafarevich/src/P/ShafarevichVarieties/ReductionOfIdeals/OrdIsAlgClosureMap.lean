import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.ValMulSmulMulSmulComm
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial SmoothHypersurfaces.ExistsSubsetBijOnFiniteIffFiniteTheory Matrix
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem ordIsAlgClosureMap : SmoothHypersurfacesBGtSummandData → ValuationSubringMatrixCondition_4 → CharZeroIsAlgClosureCondition_6 := by
  intro o existsSubalgebraIsAlgebraic s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I matrixInProof_91 ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := LieSubmoduleSubmoduleCondition_5.isAlgClosedIsLocalRing O
  have up : ∀ G : LieSubmoduleSubmoduleCondition_2 s N K, ValuationSubringAevalCondition_4 n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), aevalEquivEqMinpoly σ p = p ∧ SupportElimInrCondition d (C (algebraMap K Ω u) * aevalInProof p.val (map (algebraMap K Ω) G)) ∧
      SubgroupConditionComapCondition n d a b O (C (algebraMap K Ω u) * aevalInProof p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.globalInProof s N n d a b K _).1 (((o.globalInProof s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.valueEqZero_17
    have e1 : map (algebraMap K Ω) (C (u : K) * aevalInProof γ.val G) = C (algebraMap K Ω u) * aevalInProof (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.aevalInProof s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.aevalInProof s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.globalInProof_2 s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', hEqInProof_40, m', q'⟩ := up F' f'
  have D0Impl : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, logDiscr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) D0Impl
  have analyticAtInProof : l ≠ 0 := ne_zero_pow D0Impl.ne' (logDiscr.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := LieSubmoduleSubmoduleCondition_5.smImpl (p⁻¹ * g * p') analyticAtInProof
  refine LieSubmoduleSubmoduleCondition_5.sMemEval (fun A c => existsSubalgebraIsAlgebraic N e Ω O A c matrixInProof_91) I analyticAtInProof D0Impl.ne' logDiscr sp hEqInProof_40 h1 h2 ((o.globalInProof_7 s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.aevalInProof s N Ω _).2.2.2.1 d m).2.1, (o.aevalInProof s N Ω _).2.2.1, (o.aevalInProof s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.aevalInProof s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, logDiscr, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.globalInProof_2 s N n d a b Ω O _ m').2.2 q').1

end ProjectiveVarieties.D
