module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small
public import P.GaloisPrimeEstimates.ResidueCoordinates.FactorialBoundEqLam
public import P.GaloisPrimeEstimates.ResidueCoordinates.LogBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.RepEqUnivSup
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity3
public import P.GaloisPrimeEstimates.ResidueCoordinates.LamAddRight
public import P.GaloisPrimeEstimates.ResidueCoordinates.CardLoc
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace BasisLamTheory

theorem sumBound_3 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, eventProbability (A k) := by
  unfold eventProbability
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem locGt_4 {Γ Δ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end BasisLamTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem integralEqSum {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → mixedRenamingGroup) (Y : ℕ → MixedSampleSpace → expIdentity D N₀),
      (∀ j < G.N, (∀ k < G.n, moveVar (g j) (G.X k) = fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ∧
        moveVar (g j) G.Z = G.ZcImpl j) ∧
      IsUniformLocal (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, eventProbability (fun ω => moveVar (g j) (fun ω => expIdentity_2 b N₀ (G.factorialBound 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : mixedRenamingGroup, j < G.N →
      (∀ k < G.n, moveVar g (G.X k) = fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ∧
        moveVar g G.Z = G.ZcImpl j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := BasisLamTheory.logBound_8 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := BasisLamTheory.repEqUnivSup G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have hCNotMemAdjoin : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with hBdefImpl
  have hRepEqLeFloor : ∀ r, univSup_2 b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : MixedSampleSpace → (Fin G.N → expIdentity D (G.M 0)) := fun ω j => BasisLamTheory.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (BasisLamTheory.topInProof_16 G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → expIdentity D (G.M 0)) → (Fin G.N → expIdentity D N₀) := fun a j => expIdentity_2 b N₀ (lieLeNorm b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with matrixInProof_982
  set t : (Fin G.N → expIdentity D N₀) → (Fin G.N → expIdentity D (G.M 0)) := fun i j => expIdentity_2 b (G.M 0) (rep (i j)) with htdef
  have hInrGt_2 : ∀ (j : Fin G.N) (x : 𝓞 L), univSup_2 b x ≤ B →
      eventProbability (fun ω => lieLeNorm b (expIdentity_3 b (BasisLamTheory.top G j ω) x) ≠ lieLeNorm b (BasisLamTheory.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := BasisLamTheory.topInProof_16 G j.2
    have hi : Indep (BasisLamTheory.top G j) (fun _ : MixedSampleSpace => x) :=
      (AbsSubLeExpectEqSumDivCardTheory.indepGt hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact addLeCard_2 b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → expIdentity D N₀) (S : Set ((Fin G.N → expIdentity D (G.M 0)) × Unit)),
      eventProbability (fun ω => (T ω, ()) ∈ S) = eventProbability (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => BasisLamTheory.topIdentity_57 G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have hApplyNonneg : ∀ i : Fin G.N → expIdentity D N₀,
      eventProbability (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : eventProbability (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        eventProbability (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          lieLeNorm b (expIdentity_3 b (BasisLamTheory.top G j ω) (rep (i j))) ≠ lieLeNorm b (BasisLamTheory.top G j ω) + rep (i j)) := by
      refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hNeInProof => ?_
      by_contra hno
      push_neg at hno
      apply hNeInProof
      funext j
      show expIdentity_2 b N₀ (lieLeNorm b (expIdentity_3 b (BasisLamTheory.top G j ω) (rep (i j)))) =
        expIdentity_2 b N₀ (lieLeNorm b (BasisLamTheory.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), expIdentityIdentity, (hrep _).2.1]
    refine h1.trans ((BasisLamTheory.sumBound_3 _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), eventProbability (fun ω =>
          lieLeNorm b (expIdentity_3 b (BasisLamTheory.top G j ω) (rep (i j))) ≠ lieLeNorm b (BasisLamTheory.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => hInrGt_2 j _ (hRepEqLeFloor _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, eventProbability (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → expIdentity D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → expIdentity D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, eventProbability (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → expIdentity D N₀, τ := Finset.sum_le_sum fun i _ => hApplyNonneg i
      _ = τ * Fintype.card (Fin G.N → expIdentity D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsmImpl := cardLoc (fun ω => (T ω, ())) (BasisLamTheory.locGt_4 hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, hEV⟩ := AbsSubLeExpectEqSumDivCardTheory.disjointIdentity (Z := fun _ : MixedSampleSpace => ()) (V := fun ω => κ (T ω))
    (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (BasisLamTheory.locGt_4 hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (hsmImpl {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : eventProbability (fun ω => ((), κ (T ω)) ∈ S) =
          eventProbability (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → expIdentity D N₀, eventProbability (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → expIdentity D N₀, eventProbability (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : eventProbability (fun ω => moveVar (g j) (fun ω => expIdentity_2 b N₀ (G.factorialBound 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        eventProbability (fun ω => ∃ k ∈ Finset.range G.n, lieLeNorm b (expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ≠
          lieLeNorm b (G.X k ω) + G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) + eventProbability (fun ω => E ω ≠ κ (T ω)) := by
      refine AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.icoInProof k * lieLeNorm b (G.unpairPair j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have hZImpl : G.Z ((g j).1.symm ω) = G.ZcImpl j ω := congrFun (hg j hj).2 ω
      have hsum : BasisLamTheory.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * lieLeNorm b (G.Z ((g j).1.symm ω)) =
          BasisLamTheory.lam G ω + G.equivPerm_2 * lieLeNorm b (G.unpairPair j ω) + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω) := by
        unfold BasisLamTheory.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, hZImpl]
        unfold BasisPrimesNeZeroData.equivPerm_2
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show expIdentity_2 b N₀ (G.factorialBound 0 ((g j).1.symm ω)) = expIdentity_2 b N₀ (lieLeNorm b (BasisLamTheory.top G j ω))
      rw [BasisLamTheory.factorialBoundEqLam G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (BasisLamTheory.sumBound_3 _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, eventProbability (fun ω => lieLeNorm b (expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ≠
            lieLeNorm b (G.X k ω) + G.icoInProof k * lieLeNorm b (G.unpairPair j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => BasisLamTheory.addBound_222 G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine hEV.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le hCNotMemAdjoin
      have hdB : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [matrixInProof_982]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
