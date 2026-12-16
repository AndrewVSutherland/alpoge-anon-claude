module
public import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
public import P.WittLinearExtension.WittFrames.DepthClip

@[expose] public section

open Filter Topology

namespace ArithmeticProofFramework.Ultralimits
namespace UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} {Q Q' : (ℕ → ℕ) → Prop}

def FilterCondition (R : UltrafilterFilterAtTopUniformOnData) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.algebraMapGt, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace FilterCondition

theorem mono (h : R.FilterCondition Q) (imp : ∀ P, Q P → Q' P) : R.FilterCondition Q' :=
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem depGt (h : R.FilterCondition Q) (h' : R.FilterCondition Q') : R.FilterCondition fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem filterCondition (h : ∀ P, Q P) : R.FilterCondition Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem instMaxInProof {p : Prop} (h : p → R.FilterCondition Q) : R.FilterCondition fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact filterCondition fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.FilterCondition (Q t)) :
    R.FilterCondition fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact filterCondition fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, hinImpl⟩ := R.filterMembership_3 (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (hinImpl m)).mono fun i hi => hi.2 _ hi.1)

theorem tailGt {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.FilterCondition (Q t)) :
    R.FilterCondition fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem jLeFinrank (h : R.FilterCondition Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, hIcoInclusion, h𝒢, hinImpl⟩ := R.filterMembership_3 (fun _ => A) fun _ => hA
  exact ⟨𝒢, hIcoInclusion, h𝒢, fun P hP => hQ P ((hP.and (hinImpl 0)).mono fun i hi => hi.2 _ hi.1)⟩
end FilterCondition

theorem primesIdentity {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) : R.FilterCondition fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.algebraMapGt, p.2.Prime := R.aMembershipEventuallyMem.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.filterPrimesIffPrime.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem filterConditionGtFilter : R.FilterCondition fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i :=
  ⟨_, R.aMembershipEventuallyMem, fun _ hP => hP⟩

theorem finInProof_4 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) : (valuationSubringInProof.fin P).SubringLamCondition R := by
  have hJImpl := tendstoFilter (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => valuationSubringInProof.noConfusion h'⟩
  filter_upwards [h, hJImpl] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.primeLePow hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have h10Impl : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [valuationSubringInProof.u, coeffEqSupport, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem filterConditionGtFin : R.FilterCondition fun P => (valuationSubringInProof.fin P).SubringLamCondition R := filterConditionGtFilter.mono fun _ => finInProof_4

end UltrafilterFilterAtTopUniformOnData
end ArithmeticProofFramework.Ultralimits
