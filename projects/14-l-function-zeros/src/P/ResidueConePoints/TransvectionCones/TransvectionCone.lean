module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.TransvectionCones.HdiagUniv
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

def transvectionInProof_5 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

namespace TransvectionMulApplyOfNeTheory_2

theorem sumIdentity_575 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    transvectionInProof_5 e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [transvectionInProof_5]
  rw [dif_pos h, hc]

theorem difNegEq {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : transvectionInProof_5 e g X t = X t := by
  simp only [transvectionInProof_5]
  rw [dif_neg ht]

theorem mulIdentity_1527 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : transvectionInProof_5 e (g * h) X = transvectionInProof_5 e g (transvectionInProof_5 e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [sumIdentity_575 he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [difNegEq e _ _ ht, difNegEq e _ _ ht, difNegEq e _ _ ht]

theorem matrixEqX_9 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : transvectionInProof_5 e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [sumIdentity_575 he]
    simp [Matrix.one_apply]
  · exact difNegEq e _ _ ht

theorem matrixEqAdd_35 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    transvectionInProof_5 e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [sumIdentity_575 he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def toFunInvFun_35 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (hMulEqOne_3 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := transvectionInProof_5 e g
  invFun := transvectionInProof_5 e h
  left_inv X := by
    show transvectionInProof_5 e h (transvectionInProof_5 e g X) = X
    rw [← mulIdentity_1527 he, hMulEqOne_3, matrixEqX_9 he]
  right_inv X := by
    show transvectionInProof_5 e g (transvectionInProof_5 e h X) = X
    rw [← mulIdentity_1527 he, hgh, matrixEqX_9 he]

def zMod_26 {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem transvectionGt {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (hMulEqOne_3 : h * g = 1) {G : MixedSampleSpace → τ → ZMod (p ^ n)} (hG : IsUniformLocal G) : IsUniformLocal fun ω => transvectionInProof_5 e g (G ω) := by
  have h' : IsUniformLocal fun ω => toFunInvFun_35 he g h hgh hMulEqOne_3 (G ω) := hG.comp (uniqueApplySymmApply _)
  exact h'

theorem coneIdentity_97 (S : PrimePowerFiltrationSystem D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, ZeroFreeHalfPlane.MeasurableCondition n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : MixedSampleSpace → τ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => transvectionInProof_5 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      ZeroFreeHalfPlane.Cone.lNeCard S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      transvectionInProof_5 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [sumIdentity_575 he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [difNegEq e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [ZeroFreeHalfPlane.Cone.lNeCard, hu]
  exact spanIdentity fun t _ =>
    ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 S (hA t) (u t) (((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 t)

theorem matrixEqCone_14 (S : PrimePowerFiltrationSystem D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, ZeroFreeHalfPlane.MeasurableCondition n (A t)) (hMatrixNonneg : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : MixedSampleSpace → τ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    IsUniformLocal (fun ω => transvectionInProof_5 e (Matrix.transvection α γ c) (F ω)) ∧
      ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => transvectionInProof_5 e (Matrix.transvection α γ c) (F ω)) = ZeroFreeHalfPlane.Cone.lNeCard S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, IsUniformLocal (fun ω t => if t ∈ s then transvectionInProof_5 e T (F ω) t else F ω t) ∧
      ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω t => if t ∈ s then transvectionInProof_5 e T (F ω) t else F ω t) = ZeroFreeHalfPlane.Cone.lNeCard S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s ht0Impl ih =>
    obtain ⟨hU, hM⟩ := ih
    set ZsImpl : MixedSampleSpace → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then transvectionInProof_5 e T (F ω) t else F ω t with hZs
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, transvectionInProof_5 e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, matrixEqAdd_35 he, if_pos rfl]
      have hγ : ∀ ω, transvectionInProof_5 e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, matrixEqAdd_35 he, if_neg hαγ.symm]
      have hNeInProof : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have hZImpl : (fun ω t => if t ∈ insert (e (k, α)) s then transvectionInProof_5 e T (F ω) t else F ω t) =
          fun ω => Function.update (ZsImpl ω) (e (k, α)) (ZsImpl ω (e (k, α)) + c * ZsImpl ω (e (k, γ))) := by
        funext ω t
        by_cases httImpl : t = e (k, α)
        · subst httImpl
          simp [hZs, ht0Impl, hα, hγ]
        · simp [hZs, Function.update_of_ne httImpl, Finset.mem_insert, httImpl]
      have hst : ∀ m, ∀ μ ∈ windowRange p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [hMatrixNonneg k α γ]
        simp
      have hsh := ZeroFreeHalfPlane.Cone.updateIdentity S hA hNeInProof 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hsh
      have hU' : IsUniformLocal fun ω => zMod_26 hNeInProof c (ZsImpl ω) := hU.comp (uniqueApplySymmApply _)
      rw [hZImpl]
      exact ⟨hU', hsh.trans hM⟩
    · have hZImpl : (fun ω t => if t ∈ insert t0 s then transvectionInProof_5 e T (F ω) t else F ω t) = ZsImpl := by
        funext ω t
        by_cases httImpl : t = t0
        · subst httImpl
          have hfix : transvectionInProof_5 e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, matrixEqAdd_35 he, if_neg hd]
            · exact difNegEq e _ _ hx
          simp [hZs, ht0Impl, hfix]
        · simp [hZs, Finset.mem_insert, httImpl]
      rw [hZImpl]
      exact ⟨hU, hM⟩

end TransvectionMulApplyOfNeTheory_2

theorem coneIdentity_48 (S : PrimePowerFiltrationSystem D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, ZeroFreeHalfPlane.MeasurableCondition n (A t))
    (hMatrixNonneg : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : MixedSampleSpace → τ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => transvectionInProof_5 e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = ZeroFreeHalfPlane.Cone.lNeCard S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := TransvectionMulApplyOfNeTheory_2.hdiagUniv (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : MixedSampleSpace → τ → ZMod (p ^ n), IsUniformLocal G →
      IsUniformLocal (fun ω => transvectionInProof_5 e g (G ω)) ∧ ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω => transvectionInProof_5 e g (G ω)) = ZeroFreeHalfPlane.Cone.lNeCard S n A G)
    (fun d G hG => ⟨TransvectionMulApplyOfNeTheory_2.transvectionGt he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      TransvectionMulApplyOfNeTheory_2.coneIdentity_97 S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := TransvectionMulApplyOfNeTheory_2.matrixEqCone_14 S he hA hMatrixNonneg hαγ c h1
      simp only [TransvectionMulApplyOfNeTheory_2.mulIdentity_1527 he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem coneIdentity_30 (S : PrimePowerFiltrationSystem D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, ZeroFreeHalfPlane.MeasurableCondition n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : MixedSampleSpace → κ × Δ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : κ × Δ => b x.1) F := by
  have h := coneIdentity_48 S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), transvectionInProof_5 (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using TransvectionMulApplyOfNeTheory_2.sumIdentity_575 (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end ArtinLSeries.GaloisConjugateShifts
