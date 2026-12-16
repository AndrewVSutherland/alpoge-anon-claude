import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem wBound (n₀ n₁ : ℕ) : 2 ∈ toNNRealIdentity n₀ n₁ ∧ n₀ ∈ toNNRealIdentity n₀ n₁ ∧ n₁ ∈ toNNRealIdentity n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ toNNRealIdentity n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ toNNRealIdentity n₀ n₁ := by simp [toNNRealIdentity]

theorem BaseRedAlgebraMapOnFunData.swap {S : DepTauCardDepData} (D : BaseRedAlgebraMapOnFunData k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ toNNRealIdentity S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.InjOnSubmoduleCondition) :
    BaseRedAlgebraMapOnFunData.InjOnSubmoduleCondition { D with G := G } ∧ BaseRedAlgebraMapOnFunData.ackBound { D with G := G } = D.ackBound := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wBound S.n₀ S.n₁
  have hc : BaseRedAlgebraMapOnFunData.oneLeValuation { D with G := G } = D.oneLeValuation := by
    funext ν
    simp only [BaseRedAlgebraMapOnFunData.oneLeValuation, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.genusImpl, hD.branch, hD.normLePow, hD.valuationBound_2, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show BijectiveOfRealCondition D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [BaseRedAlgebraMapOnFunData.ackBound, hc]

theorem PowBoundAddBoundLamSqLeData.subfieldSubalgebraCondition {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : FilterNatCastData U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : DepTauCardDepData} (z : PowBoundAddBoundLamSqLeData k S) (hz : ∀ᶠ i in U, (z.map (φ i)).SubalgebraCondition (E i)) :
    z.SubalgebraCondition (h.subfieldInProof_46 E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem DistCondition.top (h : DistCondition g n₀ n₁ N L z X b e) : DistCondition g n₀ n₁ N N z X b e :=
  ⟨h.low, h.genusImpl, h.x, h.branch, h.ne, ⟨h.valuationBound_2.1.trans h.valuationBound_2.2, le_rfl⟩, h.basis⟩

theorem DistCondition.mono (h : DistCondition g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : DistCondition g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.genusImpl, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.valuationBound_2.1, h.valuationBound_2.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem DistCondition.card (h : DistCondition g n₀ n₁ N L z X b e) : asIdealEqP X + s ≤ N := by
  have := h.valuationBound_2.1.trans h.valuationBound_2.2
  omega

theorem addGePow (h : asIdealEqP X + s ≤ N) (m : ℕ) : AtTopMeasureCondition X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, AtTopMeasureCondition X s 1 L := by
  have h1 : s * m * asIdealEqP X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * asIdealEqP X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold AtTopMeasureCondition; omega, fun L hL => ?_⟩
  unfold AtTopMeasureCondition
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem boxEqM {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem coeffNonneg (hp : PluricanonicalDegree.NumberFieldPlaceCondition) {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ}
    (C : ComputableIrreducibleCondition F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem singleIdentity_7 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) {κ : Type} [Finite κ] (a : κ → AlgebraicClosureCarrier) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem valueNonneg_2 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) {κ : Type} [Finite κ] (a : κ → AlgebraicClosureCarrier) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem cLeI (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem subfieldInProof_3.gramEqDet {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : subfieldInProof_3 U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.sumEqMatrix Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end Arithmetic.Parshin.DataImpl
