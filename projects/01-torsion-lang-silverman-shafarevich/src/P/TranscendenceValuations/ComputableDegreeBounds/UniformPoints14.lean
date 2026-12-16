import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.TotalDegreeMonomialLeDenPos

set_option autoImplicit false
namespace UniformPoints.GrwDenNzTheory
open MvPolynomial SmoothHypersurfaces.EffectiveFormImpl

theorem uniformPoints_19 (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) (wd : SmoothHypersurfaces.EffectiveFormImpl.MvPolynomialTotalDegreeCondition_9) (ch : SmoothHypersurfaces.EffectiveFormImpl.PrimrecNumberFieldCondition) (grw : UniformPoints.ValAlgCondition) : UniformPoints.ComputableLangCondition := by
  obtain ⟨E₀, p0, k, mulIdentity_5, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((matrixInProof_23 _ _).2 p0.to_comp ((matrixInProof_23 _ _).2 (Computable.const 3) ((matrixInProof_23 _ _).2 (Computable.const 2) mulIdentity_5).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, cbImpl, submoduleInProof_8, fr, pairIdentity, t0, v, hvImpl, comapIffValuation⟩
  have b1Impl : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (_root_.cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, y1Impl, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => _root_.cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have valuationLtOne_9 : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (mvPolynomialBound_2 x b1Impl).1 (mvPolynomialBound_2 x b1Impl).2, aeval_X _ x⟩
  have aLePow : ∀ t, ValCondition b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, valuationLtOne_9 (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← y1Impl]
      exact valuationLtOne_9 _
  have traceEqZero : ValConditionCondition (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, cbImpl, m, submoduleInProof_8, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), pairIdentity, q1Impl ▸ aLePow _,
      fun a => ⟨t0 a, q3Impl a ▸ aLePow _⟩, fun j => ⟨one_ne_zero, (hvImpl j).1, q2Impl ▸ aLePow _, fun i => ⟨q4Impl j i ▸ aLePow _, (hvImpl j).2 i⟩⟩,
      fun k => comapIffValuation fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, n2Impl, Q, h1, h2⟩ := comapIffValuation k
    simp only [mul_one]
    refine ⟨N, n1, n2Impl, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => factorialBound (arithmeticEqMvPolynomial (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine aevalElim (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => factorialBound (arithmeticEqMvPolynomial (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos traceEqZero (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end UniformPoints.GrwDenNzTheory
