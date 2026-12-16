module
public import P.ResidueGeometry.GroupActionModules.Low
import P.ResidueGeometry.GroupActionModules.Gen

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open Filter ResidueGeometry ResidueGeometry.SupportSingleSubsetIsDenseTheory
variable {p m : ℕ}

private theorem updateLeAdd {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem lowEqAdd (d : ℕ) :
    low p m d = wittVector_3 (1 : stableGLModPow p m) fun _ : Fin d => m + 1 := by
  simp only [wittVector_3, isHomogeneousMemAlgebraMap, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [column, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : subringInProof_5 p m}

private theorem relationReflTransGen_3 (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := iffIffFgFiniteOfFinite.1 hN
  refine ValuationSubringMatrixCondition.relationReflTransGen_2 (Set.Finite.of_finite_image (f := fun K : subringInProof_5 p m =>
    {x : N | (x : VectorModPow p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem tendstoBound_2 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : stableGLModPow p m) (j : Fin d → ℕ),
    stableGL.ActsBelow g d ∧ stableGL.ActsBelow g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = wittVector_3 g j := by
  refine (relationReflTransGen_3 (lowInProof d) h).head_induction_on ⟨1, fun _ => m + 1, submoduleEqElim d,
    subalgebraInProof_39 (submoduleEqElim d), fun _ => le_rfl, lowEqAdd d⟩ ?_
  rintro K _ evalEqFderiv - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := ValuationSubringMatrixCondition.subgroupEqWittVector hj evalEqFderiv
  exact ⟨g * k, _, subalgebraInProof_30 hg hk, subalgebraInProof_39 (subalgebraInProof_30 hg hk), updateLeAdd hj l₀, rfl⟩

theorem ModulesCondition.fEqCoeff (h : ModulesCondition N) : ∃ g, ArithmeticCondition g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := lowIff.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := tendstoBound_2 le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := tendstoBound_2 (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show signIdentity g d = signIdentity 1 d by
      simp only [signIdentity]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact cEqLow hd

theorem chainClear (hN : N.FG) (le : N₀ ≤ N) {P : subringInProof_5 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : stableGLModPow p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ wittVector_3 g j → P (wittVector_3 g j) →
      P (wittVector_3 g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := lowIff.1 hN
  refine ((relationReflTransGen_3 hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ evalEqFderiv ih hK' => ?_) le_rfl).2
  obtain ⟨hLe_70, hP⟩ := ih (evalEqFderiv.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := tendstoBound_2 (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := ValuationSubringMatrixCondition.subgroupEqWittVector hj evalEqFderiv
  have := step (g * k) d _ l₀ (updateLeAdd hj l₀) (by have := hj l₀; simp; omega) hLe_70 hP
  exact ⟨hLe_70.trans evalEqFderiv.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end ArithmeticProofFramework.PrimePowerModules
