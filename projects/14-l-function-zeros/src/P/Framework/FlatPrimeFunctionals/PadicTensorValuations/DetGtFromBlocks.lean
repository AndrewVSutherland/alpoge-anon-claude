module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.CondSuccCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)]

abbrev FlatCarrier (EvalElimCondition Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ

abbrev flatInProof_3 (y : V → EuclideanPlane) (m : ℕ) (s : LeadInlCarrier V m) : EuclideanPlane := nodeInProof_2 y s.1

def FamCondition_2 (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (m R ν : ℕ) (a : FlatCarrier EvalElimCondition Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ

variable {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def detGtFromBlocks (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem mulGt_61 {a : ι → FlatCarrier EvalElimCondition Wo m ν} (h : ∀ i, FamCondition_2 T m R ν (a i))
    (w : Fin n → ι) :
    FamCondition_2 T m R (n * ν) fun x => flatInProof_4 a w fun s => detGtFromBlocks _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hIcoMembership, he⟩ := FamImpl.mulEqFinProdFinEquiv (famInProof_12 T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', hIcoMembership, funext fun x ↦ ?_⟩
  rw [he]
  simp only [flatInProof_4, ha]
  rfl

theorem FamCondition_2.evalIdentity_21 {a : FlatCarrier EvalElimCondition Wo m ν} (h : FamCondition_2 T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : FlatCarrier EvalElimCondition Wo m (n * ν), FamCondition_2 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : LeadInlCarrier V m → EuclideanPlane), G.val (labelledTensor a' p) = n * G.val (labelledTensor a p) := by
  let a' : FlatCarrier EvalElimCondition Wo m (n * ν) := fun x ↦
    flatInProof_4 (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ detGtFromBlocks _ n ν (x s)
  have e : ProtectedCondition a' (tensorPower n a) := ProtectedCondition.of_isomorphic (fun s ↦ detGtFromBlocks _ n ν) fun _ ↦ rfl
  exact ⟨a', mulGt_61 (fun _ ↦ h) _, e.2.finrankBound.lamNeZero (valueNeZero_8 h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem spaceNeZero [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (intermediateFieldAdjoin_53 : ∀ G ∈ K, PolynomialVleftCondition G T y c) (hs : ∀ G ∈ K, s < G.val (labelledTensor T y))
    (m : ℕ) :
    ∃ (r measureInProof_22 : ℕ), 0 < measureInProof_22 ∧ ∀ ν, measureInProof_22 ∣ ν → ∃ a : Fin r → FlatCarrier EvalElimCondition Wo m ν,
      (∀ i, FamCondition_2 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (labelledTensor (a i) (flatInProof_3 y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (FamCondition_2 T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (labelledTensor b (flatInProof_3 y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, hNeInProof, hlowImpl⟩ := famNeCard G h0 y (intermediateFieldAdjoin_53 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, hNeInProof⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu hnuImpl b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (labelledTensor (b G.1) (flatInProof_3 y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.continuousGt_2 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (FamCondition_2 T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (labelledTensor c (flatInProof_3 y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', hvalImpl⟩ := (hb G hG).1.evalIdentity_21 (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [hvalImpl]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ hnuImpl i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, hLe_48⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G hLe_48⟩

theorem expCard_2 {a : ι → FlatCarrier EvalElimCondition Wo m ν} (ha : ∀ i, FamCondition_2 T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(flatInProof_4 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [flatInProof_4, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact expBound_62 hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem existsFlatVleft_2 (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, EvalElimCondition v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (labelledTensor Y y) ≤ F.val (labelledTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.Vleft (flatInProof_3 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → FlatCarrier EvalElimCondition Wo m ν), (∀ i, FamCondition_2 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, CondSuccCondition F (flatInProof_3 y m) (flatInProof_4 a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (labelledTensor T y) + Flat.Vleft y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := polynomialLeCard_2 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := mulGt_61 ha w
  obtain ⟨b, hbIImpl, hStepEqLeISup, hBijOnGt, hbV⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (detGtFromBlocks _ n ν).symm (z s), fun z ↦ hbIImpl _,
    fun z ↦ (hStepEqLeISup _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hBijOnGt fun s ↦ (detGtFromBlocks _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : IsRationalTensorRestriction _ b := IsRationalTensorRestriction.sub' (fun s ↦ (detGtFromBlocks _ n ν).symm) fun _ ↦ rfl
  have := hbV (hres.lamNeZero hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.finrankBound hres _).trans ?_
  push_cast at *
  nlinarith

end ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
