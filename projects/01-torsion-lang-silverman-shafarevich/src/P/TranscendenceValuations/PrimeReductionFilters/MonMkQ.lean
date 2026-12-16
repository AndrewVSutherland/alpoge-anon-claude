import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.subgroupRingAut
open Submodule Set Module
variable {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R]
theorem mulEqDiagonal_2 {B : Type} [DecidableEq B] (S : Submodule Ω R) (E : τ → R →+ R) (st : ∀ a, ∀ g ∈ S, E a g ∈ S) (l : B → τ → ℤ) (β₀ : B)
    (ne : ∀ β ≠ β₀, ∃ a, ((l β₀ a - l β a : ℤ) : Ω) ≠ 0) (s : Finset B) (h : β₀ ∉ s) :
    ∀ v : B → R, (∀ β a, E a (v β) = l β a • v β) → v β₀ + ∑ β ∈ s, v β ∈ S → v β₀ ∈ S := by
  induction s using Finset.cons_induction with
  | empty => exact fun v _ m => by simpa using m
  | cons β s n ih =>
    intro v e m
    rw [Finset.mem_cons, not_or] at h
    obtain ⟨a, q⟩ := ne β (Ne.symm h.1)
    have := ih h.2 (fun γ => (l γ a - l β a) • v γ) (fun γ b => by rw [map_zsmul, e, smul_comm]) (by
      convert sub_mem (st a _ m) (zsmul_mem m (l β a)) using 1
      simp only [Finset.sum_cons, map_add, map_sum, e, sub_smul, smul_add, Finset.smul_sum, Finset.sum_sub_distrib]
      abel)
    rw [← Int.cast_smul_eq_zsmul Ω] at this
    exact (S.smul_mem_iff q).1 this
theorem spanMembership_7 (δ : Derivation k R R) (F : Submodule Ω R) (n : ℕ) : ∀ g ∈ F ^ (n + 1), δ g ∈ F ^ n * span Ω (δ '' F) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul]
    exact fun g m => subset_span ⟨g, m, rfl⟩
  | succ n ih =>
    intro g m
    rw [pow_succ] at m
    refine Submodule.mul_induction_on (C := fun g => δ g ∈ F ^ (n + 1) * span Ω (δ '' F)) m (fun a p b q => ?_) fun _ _ p q => map_add δ _ _ ▸ add_mem p q
    rw [δ.leibniz]
    refine add_mem (mul_mem_mul p (subset_span ⟨b, q, rfl⟩)) ?_
    rw [pow_succ', mul_assoc]
    exact mul_mem_mul q (ih a p)
variable (p : ℕ) (C : R →+ R) (Y : R)
variable (Ω) in
def submoduleInProof_18 : Submodule Ω R where
  carrier := {g | ∀ c : Ω, C (c • g) = 0}
  add_mem' a b c := by rw [smul_add, map_add, a, b, add_zero]
  zero_mem' c := by rw [smul_zero, map_zero]
  smul_mem' a _ h c := by rw [smul_smul, h]
def submoduleInProof_12 (F : Submodule Ω R) : Submodule Ω R := span Ω ((· ^ p * Y) '' F) ⊔ submoduleInProof_18 Ω C
def zilberPinkConjectureEqToL (U : Submodule Ω R) : ℕ := finrank Ω (U.map (submoduleInProof_18 Ω C).mkQ)
variable {p C Y} (h1 : ∀ a b, C (a ^ p * b) = a * C b)
def submoduleInProof_146 (Θ : Submodule Ω R) : Submodule Ω R where
  carrier := C '' Θ
  add_mem' := fun ⟨a, u, e⟩ ⟨b, v, f⟩ => ⟨a + b, add_mem u v, by rw [map_add, e, f]⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  smul_mem' := fun c _ ⟨a, u, e⟩ => ⟨c ^ p • a, smul_mem _ _ u, by rw [Algebra.smul_def, map_pow, h1, e, Algebra.smul_def]⟩
include h1
theorem lead {Θ F : Submodule Ω R} : (∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • Y) * h) ↔ submoduleInProof_12 p C Y F ≤ Θ ⊔ submoduleInProof_18 Ω C := by
  have e : ∀ (c : Ω) h, C (c • (h ^ p * Y)) = C (c • Y) * h := fun c h => by rw [← mul_smul_comm, h1, mul_comm]
  refine ⟨fun H => sup_le (span_le.2 (image_subset_iff.2 fun h m => ?_)) le_sup_right, fun H h m => ?_⟩
  · obtain ⟨g, u, v⟩ := H h m
    exact mem_sup.2 ⟨g, u, h ^ p * Y - g, fun c => by rw [smul_sub, map_sub, e, v, sub_self], add_sub_cancel _ _⟩
  · obtain ⟨g, u, n, v, w⟩ := mem_sup.1 (H (mem_sup_left (subset_span ⟨h, m, rfl⟩)))
    exact ⟨g, u, fun c => by rw [← e, ← show g + n = h ^ p * Y from w, smul_add, map_add, v, add_zero]⟩
theorem pNeNatDegree_2 (h2 : ∀ c : Ω, C (c • Y) ∈ range (algebraMap Ω R)) {T : Ω} (h3 : C (T • Y) = 1) {F F' : Submodule Ω R} (l : submoduleInProof_12 p C Y F ≤ submoduleInProof_12 p C Y F') : F ≤ F' := fun h m => by
  obtain ⟨g, u, v⟩ := (lead h1).2 l h m
  rw [← one_mul h, ← h3, ← v]
  clear v h3
  induction u using span_induction generalizing T with
  | mem x hx =>
    obtain ⟨a, q, rfl⟩ := hx
    obtain ⟨c, e⟩ := h2 T
    rw [← mul_smul_comm, h1, ← e, mul_comm, ← Algebra.smul_def]
    exact smul_mem _ _ q
  | zero => simp
  | add x y _ _ a b => rw [smul_add, map_add]; exact add_mem a b
  | smul c x _ a => rw [smul_smul]; exact a
omit h1 in
theorem fin [Fact p.Prime] [CharP R p] {V : Submodule Ω R} (f : V.FG) : ((submoduleInProof_12 p C Y V).map (submoduleInProof_18 Ω C).mkQ).FG ∧ zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y V) ≤ finrank Ω V := by
  have := Module.Finite.iff_fg.2 f
  let b := finBasis Ω V
  have l : (submoduleInProof_12 p C Y V).map (submoduleInProof_18 Ω C).mkQ ≤ span Ω (range fun i => (submoduleInProof_18 Ω C).mkQ ((b i : R) ^ p * Y)) := by
    rw [submoduleInProof_12, Submodule.map_sup, mkQ_map_self, sup_bot_eq, map_le_iff_le_comap]
    refine span_le.2 (image_subset_iff.2 fun h m => ?_)
    have e : h = ∑ i, b.repr ⟨h, m⟩ i • (b i : R) := (congrArg V.subtype (b.sum_repr ⟨h, m⟩)).symm.trans (map_sum V.subtype _ _)
    change (submoduleInProof_18 Ω C).mkQ (h ^ p * Y) ∈ span Ω _
    rw [e, sum_pow_char, Finset.sum_mul, map_sum]
    refine sum_mem fun i _ => ?_
    rw [_root_.smul_pow, smul_mul_assoc, map_smul]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have := Module.Finite.iff_fg.2 (fg_span (R := Ω) (finite_range fun i => (submoduleInProof_18 Ω C).mkQ ((b i : R) ^ p * Y)))
  exact ⟨(fg_span (finite_range _)).of_le l, (Submodule.finrank_mono l).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))⟩
omit h1 in
theorem iffFgFinrankLtFinrankOfLtLt {U U' : Submodule Ω R} (f : (U'.map (submoduleInProof_18 Ω C).mkQ).FG) (n : submoduleInProof_18 Ω C ≤ U) (l : U < U') : zilberPinkConjectureEqToL C U < zilberPinkConjectureEqToL C U' := by
  have := Module.Finite.iff_fg.2 f
  refine finrank_lt_finrank_of_lt ((map_mono l.le).lt_of_ne fun e => l.not_ge ?_)
  have := congrArg (comap (submoduleInProof_18 Ω C).mkQ) e
  rw [comap_map_mkQ, comap_map_mkQ, sup_eq_right.2 n] at this
  exact this ▸ le_sup_right
theorem aevalEqU [Fact p.Prime] [CharP R p] (h2 : ∀ c : Ω, C (c • Y) ∈ range (algebraMap Ω R)) {T : Ω} (h3 : C (T • Y) = 1) (δ : τ → Derivation k R R)
    (h4 : ∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ submoduleInProof_12 p C Y F)
    (h5 : ∀ S ≥ submoduleInProof_18 Ω C, (∀ a, ∀ g ∈ S, δ a g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) (h6Impl : ∀ a, ∀ g ∈ submoduleInProof_18 Ω C, δ a g ∈ submoduleInProof_18 Ω C)
    {E V : Submodule Ω R} {K : ℕ → Submodule Ω R} {ρ J : ℕ} (f : V.FG) (r : finrank Ω V < ρ) (hJBound_3 : ρ ≤ J) (MvPolynomialCardCondition_5 : E ≤ V)
    (ch : ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1))
    (cl : ∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) (st : submoduleInProof_12 p C Y E ≤ E ^ J * K 0 ⊔ submoduleInProof_18 Ω C) :
    ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧ ((∀ g ∈ F a ^ (J - n a) * K (n a), C g ∈ F (a + 1)) ∧
      submoduleInProof_12 p C Y (F (a + 1)) ≤ F a ^ (J - n a) * K (n a) ⊔ submoduleInProof_18 Ω C) ∧ (ρ ≤ a → F a = F ρ) := by
  obtain ⟨fVImpl, mvPolynomialInProof_44⟩ := fin (p := p) (C := C) (Y := Y) f
  have pm : ∀ {F F' : Submodule Ω R}, F ≤ F' → submoduleInProof_12 p C Y F ≤ submoduleInProof_12 p C Y F' := fun l => sup_le_sup_right (span_mono (image_mono l)) _
  have tm : ∀ {F F' : Submodule Ω R} i, F ≤ F' → F ^ (J - i) * K i ≤ F' ^ (J - i) * K i := fun i l => mul_le_mul' (pow_le_pow_left' l _) le_rfl
  have lt : ∀ {U U' : Submodule Ω R}, submoduleInProof_18 Ω C ≤ U → U < U' → U' ≤ submoduleInProof_12 p C Y V → zilberPinkConjectureEqToL C U < zilberPinkConjectureEqToL C U' := fun n l q => iffFgFinrankLtFinrankOfLtLt (fVImpl.of_le (map_mono q)) n l
  have le : ∀ {U U' : Submodule Ω R}, submoduleInProof_18 Ω C ≤ U → U ≤ U' → U' ≤ submoduleInProof_12 p C Y V → zilberPinkConjectureEqToL C U ≤ zilberPinkConjectureEqToL C U' := fun n l q => l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (lt n l q).le
  have up : ∀ Θ, Θ ⊔ submoduleInProof_18 Ω C ≤ submoduleInProof_12 p C Y (submoduleInProof_146 h1 Θ) := fun Θ => sup_le (fun g m => h4 g _ fun c => ⟨_, smul_mem _ c m, rfl⟩) le_sup_right
  let St := {s : Submodule Ω R × ℕ // E ≤ s.1 ∧ s.1 ≤ V ∧ s.2 ≤ zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y s.1) ∧ submoduleInProof_12 p C Y s.1 ≤ s.1 ^ (J - s.2) * K s.2 ⊔ submoduleInProof_18 Ω C}
  have step : ∀ s : St, ∃ s' : St, s'.1.2 ≤ ρ ∧ ((∀ g ∈ s.1.1 ^ (J - s'.1.2) * K s'.1.2, C g ∈ s'.1.1) ∧ submoduleInProof_12 p C Y s'.1.1 ≤ s.1.1 ^ (J - s'.1.2) * K s'.1.2 ⊔ submoduleInProof_18 Ω C) ∧
      (s' = s ∨ zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y s.1.1) < zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y s'.1.1)) := by
    rintro ⟨⟨F, i⟩, a1, a2, a3, a4Impl⟩
    dsimp only at a1 a2 a3 a4Impl ⊢
    have iVImpl : ∀ j ≤ ρ, submoduleInProof_146 h1 (F ^ (J - j) * K j) ≤ V := fun j l _ ⟨g, m, e⟩ => e ▸ cl j l g (tm j a2 m)
    have valuationLePow : ∀ j ≤ ρ, F ^ (J - j) * K j ⊔ submoduleInProof_18 Ω C ≤ submoduleInProof_12 p C Y V := fun j l => (up _).trans (pm (iVImpl j l))
    have argInProof : ∀ j < ρ, J - j = J - (j + 1) + 1 := fun j l => by omega
    have finsuppAntidiagIffDegree : ∀ j < ρ, F ^ (J - j) * K j ⊔ submoduleInProof_18 Ω C ≤ F ^ (J - (j + 1)) * K (j + 1) ⊔ submoduleInProof_18 Ω C := fun j l => sup_le_sup_right (by
      rw [argInProof j l, pow_succ, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le.2 fun v m η q => (ch j l v (a2 m) η q).1)) _
    have matrixInProof_114 : zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y F) < ρ := (le le_sup_right (pm a2) le_rfl).trans_lt (mvPolynomialInProof_44.trans_lt r)
    obtain ⟨n, b1Impl, b2Impl, b3Impl, b4Impl⟩ : ∃ n, i + n < ρ ∧ zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y F) + n ≤ zilberPinkConjectureEqToL C (F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C) ∧
        submoduleInProof_12 p C Y F ≤ F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C ∧ F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C = F ^ (J - (i + n + 1)) * K (i + n + 1) ⊔ submoduleInProof_18 Ω C := by
      by_contra! H
      have : ∀ n, i + n ≤ ρ → zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y F) + n ≤ zilberPinkConjectureEqToL C (F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C) ∧ submoduleInProof_12 p C Y F ≤ F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C := fun n => by
        induction n with
        | zero => exact fun l => ⟨le le_sup_right a4Impl (valuationLePow i l), a4Impl⟩
        | succ n ih =>
          intro l
          obtain ⟨c1, c2⟩ := ih (by omega)
          exact ⟨c1.trans_lt (lt le_sup_right ((finsuppAntidiagIffDegree _ l).lt_of_ne (H n l c1 c2)) (valuationLePow _ l)), c2.trans (finsuppAntidiagIffDegree _ l)⟩
      have c := (this (ρ - i) (by omega)).1.trans (le le_sup_right (valuationLePow _ (by omega)) le_rfl)
      omega
    have eq : submoduleInProof_12 p C Y (submoduleInProof_146 h1 (F ^ (J - (i + n)) * K (i + n))) = F ^ (J - (i + n)) * K (i + n) ⊔ submoduleInProof_18 Ω C := by
      refine le_antisymm (sup_le (span_le.2 ?_) le_sup_right) (up _)
      rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
      refine h5 _ le_sup_right (fun a g m => ?_) g (mem_sup_left m)
      obtain ⟨g, u, z, v, rfl⟩ := mem_sup.1 m
      rw [map_add, b4Impl]
      refine add_mem (mem_sup_left ?_) (mem_sup_right (h6Impl a z v))
      rw [argInProof _ b1Impl] at u
      refine Submodule.mul_induction_on (C := fun g => δ a g ∈ F ^ (J - (i + n + 1)) * K (i + n + 1)) u (fun x c η q => ?_) fun _ _ p q => map_add (δ a) _ _ ▸ add_mem p q
      rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, mul_comm η]
      refine add_mem ?_ ?_
      · have : F * span Ω {δ a η} ≤ K (i + n + 1) := mul_le.2 fun v m z l => by
          obtain ⟨c, rfl⟩ := mem_span_singleton.1 l
          exact mul_smul_comm c v _ ▸ smul_mem _ c ((ch _ b1Impl v (a2 m) η q).2 a).2
        refine mul_le_mul' le_rfl this ?_
        rw [← mul_assoc, ← pow_succ]
        exact mul_mem_mul c (subset_span rfl)
      · have : span Ω (δ a '' F) * span Ω {η} ≤ K (i + n + 1) := by
          rw [span_mul_span]
          refine span_le.2 ?_
          rintro _ ⟨_, ⟨v, m, rfl⟩, _, rfl, rfl⟩
          exact ((ch _ b1Impl v (a2 m) _ q).2 a).1
        refine mul_le_mul' le_rfl this ?_
        rw [← mul_assoc]
        exact mul_mem_mul (spanMembership_7 _ F _ x c) (subset_span rfl)
    have hcoordEachInl := pNeNatDegree_2 h1 h2 h3 (b3Impl.trans eq.ge)
    rw [← eq] at b2Impl
    refine ⟨⟨(submoduleInProof_146 h1 _, i + n), a1.trans hcoordEachInl, iVImpl _ b1Impl.le, (Nat.add_le_add_right a3 n).trans b2Impl, eq.le.trans (sup_le_sup_right (tm _ hcoordEachInl) _)⟩, b1Impl.le,
      ⟨fun g m => ⟨g, m, rfl⟩, eq.le⟩, (pm hcoordEachInl).eq_or_lt.imp (fun e => ?_) fun l => lt le_sup_right l (pm (iVImpl _ b1Impl.le))⟩
    rw [← e] at b2Impl
    exact Subtype.ext (Prod.ext (le_antisymm (pNeNatDegree_2 h1 h2 h3 e.ge) hcoordEachInl) (by dsimp only; omega))
  choose casesZero n1 n2Impl toNNRealSubmodule using step
  let s : ℕ → St := fun a => casesZero^[a] ⟨(E, 0), le_rfl, MvPolynomialCardCondition_5, Nat.zero_le _, st⟩
  have ssImpl : ∀ a, s (a + 1) = casesZero (s a) := fun a => Function.iterate_succ_apply' _ _ _
  have : ∀ a, casesZero (s a) = s a ∨ a < zilberPinkConjectureEqToL C (submoduleInProof_12 p C Y (casesZero (s a)).1.1) := fun a => by
    induction a with
    | zero => exact (toNNRealSubmodule _).imp_right (Nat.zero_le _).trans_lt
    | succ a ih =>
      rw [ssImpl]
      exact ih.elim (fun e => .inl (congrArg casesZero e)) fun l => (toNNRealSubmodule _).imp_right (Nat.succ_le_of_lt l).trans_lt
  have fx := (this ρ).resolve_right ((le le_sup_right (pm (casesZero (s ρ)).2.2.1) le_rfl).trans (mvPolynomialInProof_44.trans r.le)).not_gt
  refine ⟨fun a => (s a).1.1, fun a => (casesZero (s a)).1.2, rfl, fun a => ⟨n1 _, (s a).2.1, (s a).2.2.1, by simpa only [ssImpl] using n2Impl (s a), fun l => ?_⟩⟩
  refine congrArg (·.1.1) (show s a = s ρ from ?_)
  induction l with
  | refl => rfl
  | step _ ih => rw [ssImpl, ih, fx]
omit h1
section
variable {σ : Type} [DecidableEq σ] {z : σ → R} {D : σ → Derivation k R R} (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
include du
theorem evalEqCons (a : σ) (n : σ → ℕ) (s : Finset σ) : z a * D a (∏ i ∈ s, z i ^ n i) = (∑ i ∈ s, if a = i then n i else 0) • ∏ i ∈ s, z i ^ n i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    have : z a * D a (z i ^ n i) = (if a = i then n i else 0) • z i ^ n i := by
      rw [Derivation.leibniz_pow, du]
      split_ifs with e
      · subst e
        cases n a <;> simp [pow_succ]
        ring
      · simp
    rw [Finset.prod_cons, Finset.sum_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, ih, mul_left_comm, this]
    simp only [nsmul_eq_mul, Nat.cast_add]
    ring
theorem prodIdentity_132 [Fintype σ] [CharP R p] (a : σ) (n : σ → ℕ) (h : R) : z a * D a (h ^ p * ∏ i, z i ^ n i) = n a • (h ^ p * ∏ i, z i ^ n i) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, smul_zero, add_zero, smul_eq_mul, mul_left_comm, evalEqCons du]
  simp [mul_left_comm]
end
section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → R} (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (p0 : 0 < p)
include h1 mon p0
theorem valuationBound_4 (n : σ → ℕ) (i : σ) (l : n i % p + 1 ≠ p) (h : R) : C (h ^ p * ∏ i, z i ^ n i) = 0 := by
  have : ∏ i, z i ^ n i = (∏ i, z i ^ (n i / p)) ^ p * ∏ i, z i ^ (n i % p) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  rw [h1, this, h1, mon fun i => ⟨_, Nat.mod_lt _ p0⟩, if_neg fun c => l (c i), mul_zero, mul_zero]
theorem comapEqValuation (h : (σ → Fin p) → R) (β : σ → Fin p) : C ((∏ i, z i ^ (p - 1 - β i)) * ∑ α, h α ^ p * ∏ i, z i ^ (α i).1) = h β := by
  have e : ∀ α : σ → Fin p, (∏ i, z i ^ (p - 1 - β i)) * (h α ^ p * ∏ i, z i ^ (α i).1) = h α ^ p * ∏ i, z i ^ (p - 1 - β i + α i) := fun α => by
    simp only [pow_add, Finset.prod_mul_distrib]
    ring
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single β (fun α _ n => ?_) (by simp), e, h1]
  · have := mon fun i => ⟨p - 1 - β i + β i, by have := (β i).2; omega⟩
    rw [this, if_pos fun i => by have := (β i).2; dsimp only; omega, mul_one]
  · obtain ⟨i, c⟩ := Function.ne_iff.1 n
    have a := (α i).2
    have b := (β i).2
    rw [e]
    refine valuationBound_4 h1 mon p0 _ i ?_ _
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.2 c) with l | l
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
theorem valueEqZero_689 [CharP R p] {D : σ → Derivation k R R} (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (gen : ∀ g, ∃ h : (σ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1) (a : σ) (g : R) : C (D a g) = 0 := by
  obtain ⟨h, rfl⟩ := gen g
  have z0 : z a ≠ 0 := fun e => by simpa [e] using du a a
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  have e : D a (h α ^ p * ∏ i, z i ^ (α i).1) = (α a).1 • ((h α / z a) ^ p * ∏ i, z i ^ ((α i).1 + if i = a then p - 1 else 0)) := by
    refine mul_left_cancel₀ z0 ((prodIdentity_132 du a (fun i => (α i).1) _).trans ?_)
    have : z a ^ p = z a * z a ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel p0]
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true, div_pow, nsmul_eq_mul, this]
    field_simp
  rw [e, map_nsmul]
  rcases Nat.eq_zero_or_pos (α a).1 with c | c
  · rw [c, zero_smul]
  · have := (α a).2
    rw [valuationBound_4 h1 mon p0 _ a (by rw [if_pos rfl, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega), smul_zero]
end
theorem hyp {κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [f : Fact p.Prime] [CharP R p] [CharP Ω p] {t : τ → Ω} {y : κ → R} {z : τ ⊕ κ → R}
    (hz : z = Sum.elim (algebraMap Ω R ∘ t) y) (hY : Y = ∏ i, y i ^ (p - 1)) (h1 : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : τ ⊕ κ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) {D : τ ⊕ κ → Derivation k R R}
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (gen : ∀ g, ∃ h : (τ ⊕ κ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1)
    (aevalEqZero_8 : ∀ c, ∃ h : (τ → Fin p) → Ω, c = ∑ α, h α ^ p * ∏ i, t i ^ (α i).1) (mvPolynomialIff : ∀ a c, D (.inl a) (algebraMap Ω R c) ∈ range (algebraMap Ω R)) :
    (∀ c : Ω, C (c • Y) ∈ range (algebraMap Ω R)) ∧ C ((∏ i, t i ^ (p - 1)) • Y) = 1 ∧ (∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ submoduleInProof_12 p C Y F) ∧
    (∀ S ≥ submoduleInProof_18 Ω C, (∀ a, ∀ g ∈ S, D (.inl a) g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) ∧ ∀ a, ∀ g ∈ submoduleInProof_18 Ω C, D (.inl a) g ∈ submoduleInProof_18 Ω C := by
  have p0 := f.1.pos
  let o : Fin p := ⟨p - 1, Nat.sub_lt p0 one_pos⟩
  have sp : ∀ n : τ ⊕ κ → ℕ, ∏ i, z i ^ n i = (∏ i, t i ^ n (.inl i)) • ∏ i, y i ^ n (.inr i) := fun n => by
    simp [hz, Fintype.prod_sum_type, Algebra.smul_def]
  have ex : ∀ (c : Ω) (γ : κ → Fin p), ∃ a : (τ → Fin p) → Ω, C (c • ∏ i, y i ^ (γ i).1) =
      ∑ β, algebraMap Ω R (a β) * if ∀ i, (Sum.elim β γ i).1 + 1 = p then 1 else 0 := fun c γ => by
    obtain ⟨a, rfl⟩ := aevalEqZero_8 c
    refine ⟨a, ?_⟩
    rw [Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mon, ← h1, sp, mul_smul, Algebra.smul_def, map_pow]
    rfl
  have mulIdentity_16 : ∀ (h : R) (β : τ → Fin p) (γ : κ → Fin p), γ ≠ (fun _ => o) → h ^ p * ∏ i, z i ^ (Sum.elim β γ i).1 ∈ submoduleInProof_18 Ω C := fun h β γ n c => by
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨a, e⟩ := ex (c * ∏ i, t i ^ (β i).1) γ
    rw [← mul_smul_comm, h1, sp, smul_smul]
    refine mul_eq_zero_of_right _ (e.trans (Finset.sum_eq_zero fun β' _ => ?_))
    rw [if_neg fun q => n (Fin.ext (Nat.eq_sub_of_add_eq (q (.inr i)))), mul_zero]
  have evalEqSuccAbove : ∀ (h : R) (β : τ → Fin p), h ^ p * ∏ i, z i ^ (Sum.elim β (fun _ => o) i).1 = (∏ i, t i ^ (β i).1) • (h ^ p * Y) := fun h β => by
    rw [sp, mul_smul_comm, hY]
    rfl
  have dec : ∀ g, ∃ n ∈ submoduleInProof_18 Ω C, g = ∑ β : τ → Fin p, (∏ i, t i ^ (β i).1) • (C ((∏ i, t i ^ (p - 1 - β i)) • g) ^ p * Y) + n := fun g => by
    obtain ⟨h, e⟩ := gen g
    refine ⟨_, ?_, (add_sub_cancel _ _).symm⟩
    have mulIdentity_5 : ∀ β : τ → Fin p, C ((∏ i, t i ^ (p - 1 - β i)) • g) = h (Sum.elim β fun _ => o) := fun β => by
      rw [← comapEqValuation h1 mon p0 h, ← e, sp, smul_mul_assoc]
      simp [o]
    simp only [mulIdentity_5]
    rw [e, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine sum_mem fun β _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fun _ => o), ← evalEqSuccAbove]
    exact (congrArg (· ∈ submoduleInProof_18 Ω C) (add_sub_cancel_left _ _)).mpr (sum_mem fun γ m => mulIdentity_16 _ β γ (Finset.ne_of_mem_erase m))
  have t0 : ∀ a, t a ≠ 0 := fun a e => by simpa [hz, e] using du (.inl a) (.inl a)
  refine ⟨fun c => ?_, ?_, fun g F H => ?_, fun S l st g m => ?_, fun a g m c => ?_⟩
  · obtain ⟨a, e⟩ := ex c fun _ => o
    refine ⟨∑ β, a β * if ∀ i, (Sum.elim β (fun _ : κ => o) i).1 + 1 = p then 1 else 0, ?_⟩
    rw [hY]
    exact Eq.trans (by simp only [map_sum, map_mul, apply_ite (algebraMap Ω R), map_one, map_zero]) e.symm
  · have := (mon fun _ => o).trans (if_pos fun _ => Nat.sub_add_cancel p0)
    rw [sp] at this
    exact hY ▸ this
  · obtain ⟨n, a, e⟩ := dec g
    exact e ▸ add_mem (mem_sup_left (sum_mem fun β _ => smul_mem _ _ (subset_span ⟨_, H _, rfl⟩))) (mem_sup_right a)
  · obtain ⟨n, a, e⟩ := dec g
    have := mulEqDiagonal_2 S (fun a => (AddMonoidHom.mulLeft (z (.inl a))).comp (D (.inl a) : R →ₗ[k] R).toAddMonoidHom) (fun a g m => by
      have := smul_mem S (t a) (st a g m)
      rw [Algebra.smul_def] at this
      exact hz ▸ this) (fun (β : τ → Fin p) a => (β a).1) (fun _ => o) (fun β n => by
        obtain ⟨a, n⟩ := Function.ne_iff.1 n
        refine ⟨a, fun c => n (Fin.ext ?_)⟩
        rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast] at c
        exact (CharP.natCast_injOn_Iio Ω p o.2 (β a).2 c).symm) _ (Finset.notMem_erase _ Finset.univ)
      (fun β => (∏ i, t i ^ (β i).1) • (C ((∏ i, t i ^ (p - 1 - β i)) • g) ^ p * Y)) (fun β a => by
        rw [← evalEqSuccAbove, natCast_zsmul]
        exact prodIdentity_132 du (.inl a) (fun i => (Sum.elim β (fun _ => o) i).1) _) (by
        rw [Finset.add_sum_erase _ (fun β : τ → Fin p => (∏ i, t i ^ (β i).1) • (C ((∏ i, t i ^ (p - 1 - β i)) • g) ^ p * Y)) (Finset.mem_univ _), ← sub_eq_of_eq_add e]
        exact sub_mem m (l a))
    simpa [o] using (S.smul_mem_iff (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (t0 i))).1 this
  · obtain ⟨c', e⟩ := mvPolynomialIff a c
    have := valueEqZero_689 h1 mon p0 du gen (.inl a) (algebraMap Ω R c * g)
    rwa [Derivation.leibniz, ← e, map_add, smul_eq_mul, smul_eq_mul, mul_comm g, ← Algebra.smul_def, ← Algebra.smul_def, m c', add_zero] at this
end UniformBounds.subgroupRingAut
