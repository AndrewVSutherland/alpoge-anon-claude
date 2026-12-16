module
public import P.EllipticGaloisImages.FrameGaloisAction.Adjugate
public import P.EllipticGaloisImages.TorsionQExpansions.HMdefJInv
public import P.EllipticGaloisImages.FrameGaloisAction.MulIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.ExistsZMod
public import P.EllipticGaloisImages.FrameGaloisAction.ExistsNullCondition
public import P.EllipticGaloisImages.FrameGaloisAction.DetLePow

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def corollariesInProof_449 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma corollariesEqA (s : L ≃ₐ[ℚ] L) (a : F →+* L) : corollariesInProof_449 s a 0 = a := by
  ext x; simp [corollariesInProof_449]

omit [NumberField F] in
private lemma addIdentity_997 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (corollariesInProof_449 s a n) = corollariesInProof_449 s a (n + 1) := by
  ext x; simp [corollariesInProof_449, pow_succ']

private lemma aIdentity_167 {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ corollariesInProof_449 s a m = a := by
  have key : ∀ i j : ℕ, i < j → corollariesInProof_449 s a i = corollariesInProof_449 s a j → corollariesInProof_449 s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [corollariesInProof_449, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => corollariesInProof_449 s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma valuationLtOne_133 {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma ofFnIdentity_6 {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma nullCondition_12 (τ : ℍ) : NullCondition 1 τ τ := ⟨by simp, by simp⟩

private lemma zModNeZero_41 {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem existsZModConditionZMod {B : ℕ → ℕ} (hB : NumberFieldWeierstrassCurveCondition_2 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (hcmImpl : PeriodPairLatticeCondition_2 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (hpB : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hValuationIdentity_3 : NullCondition X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, NullCondition X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : vAdd w (6 * p : L) = 0)
    (hValuationLeOne_2 : 0 ≤ vAdd w (a (jInv W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ ZModCondition_3 (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := corollariesInProof_449 s a with he
  have e0 : e 0 = a := corollariesEqA s a
  have etaleInProof_2 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => addIdentity_997 s a n
  have e1 : e 1 = b := by
    have h := etaleInProof_2 0
    rw [e0, hsab] at h
    exact h.symm
  have hMultisetIdentity : ∀ i, ∀ α : ℂ, (∀ ω ∈ (periodPair_3 (f.τ (e i))).lattice, α * ω ∈ (periodPair_3 (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => nIdentity_17 f hΔ hcmImpl (e i) hα
  have zetaInProof_5 : ∀ i, ∃ X, NullCondition X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact hValuationIdentity_3⟩
    | succ i ih =>
      have h := existsNullCondition_8 f hΔ s _ _ ih
      rwa [etaleInProof_2, etaleInProof_2] at h
  choose G hG hKeyIdentity_7 using fun i => xIdentity_86 (hMultisetIdentity i) (zetaInProof_5 i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have hZImpl : ∀ i, NullCondition (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, NullCondition X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨hValuationIdentity_3, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, hKeyIdentity_7 i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := detLePow hB f hΔ hcmImpl hd (e i) (e (i + 1)) (hZImpl i).1 (hZImpl i).2
    refine zModNeZero_41 (hZImpl i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => detNeZero_6 f s (e i)
  have hrel0 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (hZImpl (i + 1)).1
    have h2 := (hZImpl (i + 1)).2
    rw [← etaleInProof_2, ← etaleInProof_2] at h1 h2
    obtain ⟨k, hk⟩ := existsZMod_4 f hΔ hj hj' hp s (e i) (e (i + 1)) (hZImpl i).1 h2
    exact ⟨k, hk⟩
  choose k hk using hrel0
  obtain ⟨m, hm1, hmdImpl, hem⟩ := aIdentity_167 hd s a
  refine ⟨m, hm1, hmdImpl, ?_⟩
  have redInProof_15 : ∀ n, NullCondition (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using nullCondition_12 (f.τ (e 0))
    | succ n ih =>
      rw [ofFnIdentity_6 Z n]
      exact nullCondition_2 ih (hZImpl n).1
  have hprodImpl : ZModCondition_3 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := redInProof_15 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := xIdentity_96 (hMultisetIdentity 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have hmapImpl : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [hmapImpl, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, hAddBound_32⟩ := ih
      obtain ⟨δ, hδ, hSBound_5⟩ := mulIdentity_494 f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', hSBound_5, ofFnIdentity_6 T n, hAddBound_32, mul_smul_comm, smul_smul]
        rfl
  have hP : ZModCondition_3 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, hAddBound_32⟩ := hS m hm1
    have hPowMembership := hMdefJInv f hp w (s ^ m) a hem hw hValuationLeOne_2 (valuationLtOne_133 hs m)
    rw [hAddBound_32, smul_pow] at hPowMembership
    rcases hε with rfl | rfl
    · simpa using hPowMembership
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using hPowMembership
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := adjugateInProof_3 m T Y (fun i => (k i : ZMod p)) hT hY hrel hprodImpl hP
  simpa [Y, Z, T, e0] using this

end Corollaries.LargeModPImage
