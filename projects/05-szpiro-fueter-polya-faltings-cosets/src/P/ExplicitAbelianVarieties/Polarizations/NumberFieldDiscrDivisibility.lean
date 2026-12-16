import P.ExplicitAbelianVarieties.GoodReduction.IsAdmissible
import P.ExplicitAbelianVarieties.TorsionGaloisAction.RangeSumCondition
import P.ExplicitAbelianVarieties.GoodReduction.Isomorphic
import P.ExplicitAbelianVarieties.Polarizations.DegLin

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module

theorem xEqZero_11 {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem pIdentity_39 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, hvImpl⟩ := IsAlgClosedValuationPrimesCondition.rangeEqPow_14 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := hvImpl S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem powEqZ (γ : RingAut algebraicClosureInProof) (Z : Finset algebraicClosureInProof) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : algebraicClosureInProof => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite algebraicClosureInProof)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField L] [NumberField M] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof}
  {g p : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
    [Fact p.Prime] {ι : algebraicClosureInProof →+* PadicAlgCl p}

omit [NumberField K] in
theorem pIdentity_10 {γ : algebraicClosureInProof_2 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : AlgebraMapCarrier A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (explicitBoundsAbelianVariety K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (xEqZero_11 ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem finrankBound_64 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : algebraicClosureInProof_2 L, IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ (restrictImpl le γ)) :
      ∃ Y : AddMonoidEndSubmoduleAltData L e ε (Fin n), ∀ γ : algebraicClosureInProof_2 L,
      ((∀ (j : ℕ) (P : AlgebraMapCarrier A), 2 ^ j • P = 0 → restrictImpl le γ • P = P) → ∀ j,
        ExplicitBoundsCondition_5 Y.Φ γ (2 ^ j)) ∧
        ∀ a : ExplicitBoundsCarrier (Fin n), ∃ a' : ExplicitBoundsCarrier (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          restrictImpl le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.existsSubmoduleConditionSubmodule
  let w : algebraicClosureInProof_2 L →* AddMonoid.End (AlgebraMapCarrier A) :=
    (DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier A)).comp (restrictImpl le)
  let ρ : ι → ExplicitBoundsCarrier (Fin n) →+ AlgebraMapCarrier A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := mNeSubmodule a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleInProof_55 (Fin n) := z.low
  have up : ∀ a ∈ submoduleInProof_55 (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    IsAlgClosedValuationPrimesCondition.existsAddMonoidEnd_2 w ρ (submoduleInProof_55 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := coprimeDvdPow (r := 2) l z.iso.ne
  have fx : ∀ γ : algebraicClosureInProof_2 L, (∀ (j : ℕ) (P : AlgebraMapCarrier A), 2 ^ j • P = 0 →
    restrictImpl le γ • P = P) →
      ∀ j, ExplicitBoundsCondition_5 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (IsAlgClosedValuationPrimesCondition.xEqZero_16 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicClosureAddMonoidEndConstr ε θ Φ := by
    refine leftNeZeroOfMulInjective_2 minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : FactorialCarrier (Fin n) N × ι =>
        pIdentity_7 (ρ x.2 (explicitBounds_9 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := subMemSubmodule_3 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (restrictImpl le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.pIdentity_20.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem pIdentity_31 (b : IsAlgClosedValuationPrimesCondition.KerSubmoduleIsOfFinAddOrderData A X π) (t : p ≠ 2)
    (h : ∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ (j : ℕ) (P : AlgebraMapCarrier A),
      2 ^ j • P = 0 → γ • P = P) {γ : algebraicClosureInProof_2 K}
    (f : ExplicitBoundsCondition_4 ι 1 γ.1) : ∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    IsAlgClosedValuationPrimesCondition.submoduleConditionIffSubmodule (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have honeImpl : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.minpolyIdentity.ex, map_one, expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, hSpecMapEqCover_2⟩ := BotLtDvdMulTheory.zIdentity_5 (K := K) (by norm_num) honeImpl
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, hSpecMapEqCover⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier A)).comp (restrictImpl le₁))
      fin le_rfl
    ((pIdentity_5 fin).imp fun S k γ => k (restrictImpl le₁ γ))
  obtain ⟨Y, hY⟩ := finrankBound_64 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(hSpecMapEqCover (restrictImpl le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : SubalgebraValuationCondition (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K algebraicClosureInProof))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := hSpecMapEqCover_2 γ (zIdentity_23 E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 d))))) f
      honeImpl)
  have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : algebraicClosureInProof_2 K₂) (i : ExplicitBoundsCondition_4 ι 1 τ.1) :=
    (hY τ).1 (h (restrictImpl (le₁.trans le₂) τ) i)
  refine pIdentity_10 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.gEqInl fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (primQuotientAddGroup Y t (by
    decide) dvd_rfl
    (minpolyIdentityPrimeDvdPrimeIffEqGt Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem iffPrimeOut (b : IsAlgClosedValuationPrimesCondition.KerSubmoduleIsOfFinAddOrderData A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (hRDivisibility : 8 ∣ r) :
    (∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : algebraicClosureInProof_2 K, ExplicitBoundsCondition_4 ι 1 γ.1 → ∀ P : AlgebraMapCarrier A, 4 • P = 0 →
        γ • P = P) ∧
        CompletionCondition.SubmoduleConditionCondition_29 ι fun c : FactorialCarrier (Fin g) r => X.θ (explicitBounds_9 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    minpolyIdentityPrimeDvdPrimeIffEqGt X t r₀ hRDivisibility fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => pIdentity_31 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_11 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.overSpec τ (restrictImpl b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (restrictImpl b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.avImpl.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := powEqZ γ.1 (S ∪ Finset.univ.image fun i => (β i : algebraicClosureInProof))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ExplicitBoundsCondition_4 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using CompletionCondition.succInProof_5 f k
  refine pIdentity_39 (fun n z => (explicitBoundsAbelianVariety K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine pIdentity_10 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.gEqInl (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.overSpec ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (primQuotientAddGroup X t r₀ hRDivisibility u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

theorem normDistinct {I : Type} {p : ℕ} [Fact p.Prime] (ι : algebraicClosureInProof →+* PadicAlgCl p)
    {e : algebraicClosureInProof →+* ℂ} {c c' : ℂ}
    {y y' : I → algebraicClosureInProof} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem subNeNorm {n g : ℕ} {y : FactorialCarrier (Fin g) 8 → algebraicClosureInProof} :
    ToLexCondition_2 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : algebraicClosureInProof →+* PadicAlgCl p), n < p → ∀ b : FactorialCarrier (Fin g) 8, ∃ b',
      (∃ l, 4 • (explicitBounds_4 b' - explicitBounds_4 b) = explicitBounds_2 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have isOpenMemTarget (b b' : FactorialCarrier (Fin g) 8) (t) :
    valuationInteger b' = valuationInteger b + 2 • t ↔
    4 • (explicitBounds_4 b' - explicitBounds_4 b) = explicitBounds_2 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (isOpenMemTarget b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (isOpenMemTarget b c t).2 q⟩, rfl⟩, z, le a⟩

theorem lowInfinitePlace : NumberFieldAlgebraicNumbersCondition_4 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, infinitePlaceInProof, hy⟩
  rw [subNeNorm]
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  let j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure (IsAlgClosedValuationPrimesCondition.grpProper A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ explicitBounds_3 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_5 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact addSubgroupIff_4.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := addSubgroupIff_4.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (IsAlgClosedValuationPrimesCondition.inlEqFromCols_2 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, N₀, hj⟩ hε
  have point (c : FactorialCarrier (Fin g) 8) :
    explicitBounds_6 (explicitBounds_9 c) = explicitBounds_4 c := by
      ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9]
  have value (c) : κ * e (y c) = X.c * e (X.θ (explicitBounds_9 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.minpolyIdentity.polynomialMvPolynomial (explicitBounds_9 c) :)
  have c₀ : X.c ≠ 0 := (algebraicClosureNeZero X.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have isOpenMemTarget (c c' : FactorialCarrier (Fin g) 8) :
    4 • (explicitBounds_9 c' - explicitBounds_9 c) ∈ submoduleInProof_55 _ ↔ ∃ l,
    4 • (explicitBounds_4 c' - explicitBounds_4 c) = explicitBounds_2 l := by
    rw [submoduleIff_10,
      show explicitBounds_6 (4 • (explicitBounds_9 c' - explicitBounds_9 c)) = 4 • (explicitBounds_4
      c' - explicitBounds_4 c) by
        ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : algebraicClosureInProof →+* PadicAlgCl p) (lt : n < p) :=
      (iffPrimeOut (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : SubalgebraValuationCondition (PlaceImpl.heightOneSpectrum_5 (ι.comp (algebraMap K algebraicClosureInProof))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.iffAboveAlgebraicClosure _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(isOpenMemTarget c c').1 q.1, normDistinct ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : SubalgebraValuationCondition w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.iffAboveAlgebraicClosure _).1 ((SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (iffPrimeOut (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(isOpenMemTarget c c').2 q.1, normDistinct _ infinitePlaceInProof value q.2⟩⟩ γ f m R
      fun d => o ((D.iffAboveAlgebraicClosure _).2 (Int.natCast_dvd_natCast.2 d))

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}

theorem UniformlyEncardCondition.expDifferentiableEqExp_6 {l : FinInProof (Fin g)} (hl : X.map l = 0)
    (t : FinInProof (Fin g)) :
    expDifferentiable 1 (16 • l) (expDifferentiable 1 t (expInProof_6 X.Ω)) = expInProof_3
      (2 * explicitBounds ((16 : ℝ) • t) l) • expDifferentiable 1 t (expInProof_6 X.Ω) := by
  conv_rhs => rw [← (UniformlyEncardCondition.integralCastSmulEqNsmul (X := X)).2 l hl]
  rw [expIdentity_14, expIdentity_14, add_comm,
    dotProductCommEq _ t, mulIdentity_189, explicitBoundsIdentity, smul_smul,
    ← expIdentity_4]
  congr 2
  push_cast
  ring

theorem keyIntermediateField : SubmoduleSpanCondition_9 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (FactorialCarrier (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 b)) →
        F ∈ Submodule.span ℂ (Set.range X.evalIdentity_10) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : DetIdentityCondition X.map.ker ((16 : ℝ) • explicitBounds_4 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - expInProof_3 (2 * explicitBounds ((16 : ℝ) • explicitBounds_4 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (explicitBounds ((16 : ℝ) • explicitBounds_4 a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - expInProof_3 (2 * explicitBounds ((16 : ℝ) • explicitBounds_4 a) l))⁻¹ *
        (c b *
        (expInProof_3 (2 * explicitBounds ((16 : ℝ) • explicitBounds_4 b) l) - expInProof_3
          (2 * explicitBounds ((16 : ℝ) • explicitBounds_4 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, expDifferentiableIdentity_2]
        simp only [expDifferentiableIdentity, UniformlyEncardCondition.expDifferentiableEqExp_6 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (expInProof_3 (2 * explicitBounds ((16 : ℝ) • explicitBounds_4 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.pNeEval.expDifferentiableIdentity_3 (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.formInProof.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField IntermediateField

variable {L : intermediateFieldInProof_5} [NumberField L] {p n : ℕ}

private theorem oneLeRingOfIntegers [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) {γ : RingAut AlgebraicClosureCarrier}
    {z : AlgebraicClosureCarrier} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    PlaceImpl.oneLeNorm_6 (PlaceImpl.asIdealIdeal_2 h)
    (ι.comp ((γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp (algebraMap L AlgebraicClosureCarrier)))
    (ι.comp (algebraMap L AlgebraicClosureCarrier)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) AlgebraicClosureCarrier
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (PlaceImpl.normLeC_8
    ((ι.comp ((γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem numberFieldDiscrDivisibility : NumberFieldPrimeCondition_4 := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : intermediateFieldInProof_5) := {}
    refine discrDivisibility_3 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((SubalgebraValuationCondition.iffAboveAlgebraicClosure ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ AlgebraicClosureCarrier), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := oneLeRingOfIntegers (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (PlaceImpl.normLeOneInProof (ι.comp (algebraMap L AlgebraicClosureCarrier)) _))

end ExplicitAbelianVarieties

end
