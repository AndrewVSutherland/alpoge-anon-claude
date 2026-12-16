module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem bBound_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem monotoneGtPow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (bBound_4 hG) m _

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem addLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [powBoundInProof_49 hG (G^[i] b)]

private theorem mulLeMax_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [powBoundInProof_49 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem powBoundInProof_131 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [logDiscr] using Real.log_nonneg h

private theorem valueNonneg_7 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

private theorem submoduleDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    submoduleDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') :
    submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound h))

private theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : SubmoduleDenCondition p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    SubmoduleDenCondition p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submoduleDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmoduleLe _ hk) _) (submoduleDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submoduleDepBound hk hB,
    SetLike.le_def.1 (mul_le_mul' (unfoldSubmoduleLe _ hk) (submoduleDepBound hk)) hB'⟩

private theorem denNum_8 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M) (hk : k ≤ k') (hJImpl : 0 ≤ J) :
    NumberFieldDenMvPolynomialCofData den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJImpl)⟩

theorem liftCondition_46 : LiftCondition_15 := by
  intro G G' hGG' numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, hkill⟩ := numBoundInProof n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', naturalInProof_42, hk'⟩ := hkill k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have hLeTransIdentity_15 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hLeTransIdentity_15) hr0.le)
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (boundedDegree hden hLeTransIdentity_15) (fun l => boundedDegree (hnum l) hLeTransIdentity_15) hr₁
  have kInProof : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => monotoneGtPow_2 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (monotoneGtPow_2 hG hij g)
    have ht2Impl : t ≤ G^[2] g :=
      ht.trans (powBoundInProof_131 hG (addLeMax hG (up 0 (by omega)) (hgi 0)))
    have hLtSuccIffIdentity : a ≤ G^[6] g :=
      mulLeMax_2 hG (up 5 (by omega)) (addLeMax hG (mulLeMax_2 hG
        (mulLeMax_2 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 ht2Impl (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (addLeMax hG (lift 6 (addLeMax hG (hgi 0) (hgi 0)) (by norm_num)) hLtSuccIffIdentity)
    have hPowEqAdd_2 : g₁ ≤ G^[9] g :=
      addLeMax hG (addLeMax hG (lift 7 (addLeMax hG (hgi 6) hLtSuccIffIdentity) le_rfl)
        (lift 7 hLtSuccIffIdentity (by norm_num))) (naturalInProof_42.trans (powBoundInProof_131 hG hs))
    exact (powBoundInProof_131 hG hPowEqAdd_2).trans ((monotoneGtPow_2 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) kInProof.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm hfam => ?_⟩
  have hJImpl : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (oneBound_5 F)).trans_le hP.discr) kInProof.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right hJImpl).1 ((valueNonneg_7 _).trans (hP.size l).1), (hP.size l).2⟩
  refine hmainImpl F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (denNum_8 hP (le_max_left _ _) hJImpl.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hPDvdM s hProdEqDerivation
    exact denNum_2 (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) hProdEqDerivation hτ
      (hfam p (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM s)) (le_max_right _ _)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
