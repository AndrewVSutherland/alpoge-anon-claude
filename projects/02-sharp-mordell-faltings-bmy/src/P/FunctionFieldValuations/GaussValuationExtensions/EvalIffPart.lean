import P.FunctionFieldValuations.GaussValuationExtensions.SubringGtValuationCondition
import P.FunctionFieldValuations.GaussValuationExtensions.Mul

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace ClosureInductionMemTorsionOfIffTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aevalAevalMemGen {R : Subring K} (c : EtaleCoordinates K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [EtaleCoordinates.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (genMembership (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (algebraMapMemGen (hp i j)) (pow_mem (genMembership (by simp)) _)

theorem powMemGen {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using algebraMapMemGen ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end ClosureInductionMemTorsionOfIffTheory
open ClosureInductionMemTorsionOfIffTheory

theorem evalIffPart (h : UnivEraseContractData) : UnivFilterCondition := by
  intro K L _ _ _ _ _ _
  refine ⟨evalIff_12, fun m Q d k Δ => ⟨subringGtValuationCondition Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.valuationConditionIff b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.chartImpl b c hc
      exact genBound.2 ⟨fun _ => algebraMapMemGen, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.valuationConditionIff b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (aevalAevalMemGen c fun i j => ((G.chartImpl b c hc).2.1.coeff i j).2)
    refine pEqZero_6 (Δ.valuationConditionIff b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.valuationConditionIff b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.chartImpl b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.univErase_3 K L m Q R c g
      exact (zIdentity_48 H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (genBound.2 ⟨fun _ => algebraMapMemGen, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (genMembership (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((zEqZero_7 H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [zEqZero_7 H]
  · exact part false
  · exact part true
  · have pairIdentity : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      genBound_2 le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (zIdentity_48 H (l false) ⟨Δ.f, (G.mem false).2⟩ pairIdentity (l true (G.mem true).2)
      (powMemGen (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, genMembership ⟨i, by simp⟩⟩
    · refine ⟨2, genMembership ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 pairIdentity)]

end Arithmetic.FunctionFieldValuations
