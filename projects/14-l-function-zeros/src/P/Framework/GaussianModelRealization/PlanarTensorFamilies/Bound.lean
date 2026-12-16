module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.DataAt
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ElimBlankElim

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory

def bound (h s L p : ℝ) (n : ℕ) (R G bs discriminantDeriv : ℝ) : ℝ :=
  (subringInProof_5.addBound_20 R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (discriminantDeriv ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem expLeBound (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → mvPolynomialMatrix A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → mvPolynomialMatrix A} (ha' : ∀ j, (elimInProof_60 ρ a j).ZXCondition (a' j))
    (hY : (adjoinIdentity h (cardOrderEmbOfFin ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (adjoinIdentity h (cardOrderEmbOfFin ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((adjoinIdentity s (cardOrderEmbOfFin ρ A c') a v).ex F s)
        ((adjoinIdentity h (cardOrderEmbOfFin ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have hG0Impl : 0 < G := by nlinarith [Real.pi_pos]
  have hvImpl : ∀ t, 0 < t → (aevalIdentity_17 a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (adjoinIdentity t (cardOrderEmbOfFin ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [adjoinIdentityEqExp_2 t a v F rfl ht, le_antisymm (subringInProof_5.recZModLeRflLe F _ h t t hG0Impl)
      (subringInProof_5.recZModLeRflLe F _ t h t hG0Impl)]
    simp only [subringInProof_5.ex]
    rw [kroneckerMapTraceEnd.powIdentity_34 F ht hG0Impl, Real.mul_rpow (Real.exp_pos _).le (kroneckerMapTraceEnd.valueNonneg_16 _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (subringElimBlank a v).ex F h h h ≤ ((subringElimBlank a v).intermediateFieldGt .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have i2Impl := (matrixComapSubmodule (s := h) (b := cardOrderEmbOfFin ρ A 0) (fun k => mvPolynomialMatrix.ZXCondition.reflImpl _) ha'
      (Matrix.fromCols v 1)).sumLeCard F hh
    rw [adjoinIdentityEqExp_2 h _ _ F rfl hh, adjoinIdentityEqExp_2 h _ _ F rfl hh] at i2Impl hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((recZModZXCondition h a v h).sumLeCard F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact i2Impl.trans hY
  have st := subringInProof_5.dataAt (subringSubmoduleMembership a v) hg hh hs hR
    (fun l => ((a l.1).normBoundInProof_6 l.2).trans (ha l.1)) hG n
  rw [inlEqAevalIdentity, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    hvImpl s hs0, hvImpl h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem tendstoGtLog_3 {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs discriminantDeriv : S → ℝ} {AnalyticAtCondition_3 discriminantDerivTendsto : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 AnalyticAtCondition_3)) (tendstoInProof_16 : Tendsto discriminantDeriv 𝒰 (𝓝 discriminantDerivTendsto)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (discriminantDeriv σ)) 𝒰
      (𝓝 (bound h s L p n 0 s AnalyticAtCondition_3 discriminantDerivTendsto)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((tendstoInProof_16.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem powBoundInProof_335 {h s ϱ p AnalyticAtCondition_3 discriminantDerivTendsto : ℝ} (hh : 0 < h) (hs : 0 < s) (hLamBound_3 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s AnalyticAtCondition_3 discriminantDerivTendsto) : ϱ ≤ AnalyticAtCondition_3 + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (discriminantDerivTendsto ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, subringInProof_5.addBound_20, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k hLamBound_3,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem xLePow_14 {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
