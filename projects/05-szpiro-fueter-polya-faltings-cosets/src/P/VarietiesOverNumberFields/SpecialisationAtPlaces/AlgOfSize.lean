module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety

theorem exceptionalInProof {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvImpl⟩

theorem algOfSize {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

theorem liftCondition_20 {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : PointImpl K F}
    (hz : AlgOfSizeCondition e' y z) : AlgOfSizeCondition e y z :=
  fun f hf => hz f (algOfSize h hf)

theorem sizeBound_2 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} {𝒜 : V.Atlas q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.CardNatAbsCondition g) : 𝒜.CardNatAbsCondition g' :=
  ⟨h𝒜.1.trans h, fun i j => algOfSize h (h𝒜.2 i j)⟩

theorem arithmeticLiftCondition_5 {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {aevalEqPolynomial : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : KaehlerDifferentialCondition_2 g τ aevalEqPolynomial t b) : KaehlerDifferentialCondition_2 g' τ aevalEqPolynomial t b := by
  intro O hO
  obtain ⟨u, hu, hvImpl⟩ := hb O hO
  exact ⟨u, fun i => algOfSize h (hu i), hvImpl⟩

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aevalEqC {K F : Type} [Field K] [Field F] (z : PointImpl K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [aevalEqC z ha, aevalEqC z hb, aevalEqC z (mul_mem ha hb), ← map_mul]
  rfl

theorem valuationNeZero {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : PointImpl K F} {g : ℕ} (hz : AlgOfSizeCondition (G g) y z)
    {c : K} (hc : AlgOfSize g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : AlgOfSize (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have hcmImpl : c ∈ z.A := hz c (algOfSize ((Nat.le_succ g).trans (mulLePow_3 hG g)) hc)
  have hInvZpow : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← algebraMapInProof_2 z hcmImpl hInvZpow, mul_inv_cancel₀ h0]
    rw [aevalEqC z (one_mem _)]
    exact map_one z.φ
  exact ⟨hcmImpl, hInvZpow, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem algOfSize_43 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : AlgOfSize g y κ)
    (hφ : AlgOfSize g y φ) (hh : AlgOfSize g y h) :
    AlgOfSize (G (G g)) y (κ / φ) ∧ AlgOfSize (G (G (G g))) y (κ / φ * h) := by
  let E : FieldCharZeroCharZeroQuotData := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (mulLePow_3 hG g)
  have hFInProof : G g ≤ G (G g) := (Nat.le_succ _).trans (mulLePow_3 hG _)
  have hInjectiveEqMvPolynomial : AlgOfSize (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have hdivImpl : AlgOfSize (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (algOfSize hg hκ) hInjectiveEqMvPolynomial).2.1 :)
  exact ⟨hdivImpl, ((hS.1 E (G (G g)) (κ / φ) h hdivImpl (algOfSize (hg.trans hFInProof) hh)).2.1 :)⟩

end Arithmetic.CompleteVarieties.LiftCondition_4
