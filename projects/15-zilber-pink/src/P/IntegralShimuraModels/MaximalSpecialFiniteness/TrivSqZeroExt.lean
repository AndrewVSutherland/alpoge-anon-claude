import Mathlib
import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem

set_option autoImplicit false

namespace PureShimura.IntegralExpansions
open scoped Matrix

section trivSqZeroExt_15
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {r : ℕ}

def trivSqZeroExt_9 (y : Fin r → κ) (e : Fin r → ℕ) : κ := ∏ j, y j ^ e j

theorem matrixOfApplyEq_4 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ) (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (i b : Fin r) : D i (y b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun hD i) b
  simpa [Matrix.of_apply, Matrix.one_apply] using h

theorem prodEqZero_5 {ι : Type} (E : Derivation ℤ κ κ) (s : Finset ι) (f : ι → κ)
    (h : ∀ j ∈ s, E (f j) = 0) : E (∏ j ∈ s, f j) = 0 :=
  Finset.prod_induction f (fun a => E a = 0)
    (fun a b ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero E) h

theorem updateIdentity_29 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (e : Fin r → ℕ) :
    D i (trivSqZeroExt_9 y e) = (e i : κ) * trivSqZeroExt_9 y (Function.update e i (e i - 1)) := by
  unfold trivSqZeroExt_9
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => y j ^ Function.update e i (e i - 1) j) (Finset.mem_univ i)]
  have hR : (∏ j ∈ Finset.univ.erase i, y j ^ Function.update e i (e i - 1) j) =
      ∏ j ∈ Finset.univ.erase i, y j ^ e j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk : D i (∏ j ∈ Finset.univ.erase i, y j ^ e j) = 0 := by
    refine prodEqZero_5 (D i) _ _ fun j hj => ?_
    rw [Derivation.leibniz_pow, matrixOfApplyEq_4 y D hD, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)),
      smul_zero, smul_zero]
  rw [hR, Derivation.leibniz, hk, Derivation.leibniz_pow, matrixOfApplyEq_4 y D hD, if_pos rfl,
    Function.update_self]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, mul_one]
  ring

theorem powEqDescFactorial (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (c : κ) (hc : D i c = 0)
    (e : Fin r → ℕ) (k : ℕ) :
    (⇑(D i))^[k] (c * trivSqZeroExt_9 y e) =
      c * ((e i).descFactorial k : κ) * trivSqZeroExt_9 y (Function.update e i (e i - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, updateIdentity_29 y D hD, Derivation.leibniz, hc,
      Derivation.map_natCast]
    simp only [Function.update_self, Function.update_idem, smul_eq_mul, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

def endInProof_24 (D : Fin r → Derivation ℤ κ κ) (b : Fin r → ℕ) (l : List (Fin r)) : Module.End ℤ κ :=
  (l.map fun i => ((D i : κ →ₗ[ℤ] κ)) ^ (b i)).prod

theorem mulEqDescFactorial (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (b : Fin r → ℕ) (c : κ) (hc : ∀ j, D j c = 0)
    (l : List (Fin r)) (hl : l.Nodup) (e : Fin r → ℕ) :
    endInProof_24 D b l (c * trivSqZeroExt_9 y e) =
      c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ) *
        trivSqZeroExt_9 y (fun j => if j ∈ l then e j - b j else e j) := by
  induction l with
  | nil => simp [endInProof_24]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [endInProof_24] at ih ⊢
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl.2, Module.End.pow_apply,
      Derivation.coeFn_coe]
    have hc' : D i (c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ)) = 0 := by
      rw [Derivation.leibniz, hc, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
    rw [powEqDescFactorial y D hD i _ hc']
    have he : (if i ∈ l then e i - b i else e i) = e i := if_neg hl.1
    rw [he, List.map_cons, List.prod_cons, Nat.cast_mul]
    have hu : Function.update (fun j => if j ∈ l then e j - b j else e j) i (e i - b i) =
        fun j => if j ∈ i :: l then e j - b j else e j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp [hj]
    rw [hu]
    ring

theorem prodGt_61 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) :
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hNeInProof
  push_neg at hNeInProof
  obtain ⟨a1, ha1Impl⟩ := hNeInProof
  have hS : (Finset.univ.filter fun a => g a ≠ 0).Nonempty := ⟨a1, by simp [ha1Impl]⟩
  obtain ⟨a0, hUnivFilter_6, hmax⟩ := (Finset.univ.filter fun a => g a ≠ 0).exists_max_image
    (fun a => ∑ i, (a i).1) hS
  have ha0 : g a0 ≠ 0 := (Finset.mem_filter.mp hUnivFilter_6).2
  have hc : ∀ a j, D j ((g a : κ)) = 0 := by
    intro a j
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (g a).2
    rw [← hz]
    change D j (z ^ p) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hg' : ∑ a, (g a : κ) * trivSqZeroExt_9 y (fun i => (a i).1) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    rfl
  have h1 := congrArg (endInProof_24 D (fun i => (a0 i).1) (List.finRange r)) hg'
  rw [map_sum, map_zero, Finset.sum_eq_single a0] at h1
  · rw [mulEqDescFactorial y D hD _ _ (hc a0) _ (List.nodup_finRange r)] at h1
    have hM : trivSqZeroExt_9 y (fun j => if j ∈ List.finRange r then (a0 j).1 - (a0 j).1 else (a0 j).1) = 1 := by
      simp [trivSqZeroExt_9]
    rw [hM, mul_one] at h1
    have hP : (((List.finRange r).map fun i => (a0 i).1.descFactorial (a0 i).1).prod : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ p, hp.prime.dvd_prod_iff]
      rintro ⟨m, hm, hdvd⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      rw [Nat.descFactorial_self, hp.dvd_factorial] at hdvd
      exact absurd (a0 i).2 (not_lt.mpr hdvd)
    have := (mul_eq_zero.mp h1).resolve_right hP
    exact ha0 (Subtype.ext (by simpa using this))
  · intro a _ ha
    rw [mulEqDescFactorial y D hD _ _ (hc a) _ (List.nodup_finRange r)]
    by_cases hlt : ∃ i, (a i).1 < (a0 i).1
    · obtain ⟨i, hi⟩ := hlt
      have h0 : ((List.finRange r).map fun j => (a j).1.descFactorial (a0 j).1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i,
          Nat.descFactorial_eq_zero_iff_lt.mpr hi⟩)
      rw [h0]; simp
    · push_neg at hlt
      have hga : g a = 0 := by
        by_contra hga
        have hle := hmax a (by simp [hga])
        obtain ⟨i, hi⟩ : ∃ i, (a0 i).1 < (a i).1 := by
          by_contra h
          push_neg at h
          exact ha (funext fun i => Fin.ext (le_antisymm (h i) (hlt i)))
        have hlt' : ∑ j, (a0 j).1 < ∑ j, (a j).1 :=
          Finset.sum_lt_sum (fun j _ => hlt j) ⟨i, Finset.mem_univ _, hi⟩
        exact absurd hle (not_le.mpr hlt')
      simp [hga]
  · intro h; exact absurd (Finset.mem_univ a0) h

end trivSqZeroExt_15


section trivSqZeroExt_13
variable {κ : Type} [Field κ]

structure SubfieldTrivSqZeroExtData (κ : Type) [Field κ] where
  L : Subfield κ
  d : κ → κ

instance instPreorderInProof : Preorder (SubfieldTrivSqZeroExtData κ) where
  le P Q := P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a
  le_refl P := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans P Q R h1 h2 := ⟨h1.1.trans h2.1, fun a ha => (h1.2 a ha).trans (h2.2 a (h1.1 ha))⟩

theorem iffIff_21 {P Q : SubfieldTrivSqZeroExtData κ} : P ≤ Q ↔ P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a := Iff.rfl

def TrivSqZeroExtCondition (F : Subfield κ) (P : SubfieldTrivSqZeroExtData κ) : Prop :=
  F ≤ P.L ∧ (∀ a ∈ F, P.d a = 0) ∧
    ∀ a ∈ P.L, ∀ b ∈ P.L, P.d (a + b) = P.d a + P.d b ∧ P.d (a * b) = a * P.d b + b * P.d a

theorem ubBound (F : Subfield κ) (c : Set (SubfieldTrivSqZeroExtData κ)) (hcs : c ⊆ {P | TrivSqZeroExtCondition F P})
    (hc : IsChain (· ≤ ·) c) (y0Impl : SubfieldTrivSqZeroExtData κ) (hy : y0Impl ∈ c) :
    ∃ ub ∈ {P | TrivSqZeroExtCondition F P}, ∀ z ∈ c, z ≤ ub := by
  classical
  haveI : Nonempty c := ⟨⟨y0Impl, hy⟩⟩
  have two : ∀ P ∈ c, ∀ Q ∈ c, ∃ R ∈ c, P ≤ R ∧ Q ≤ R := by
    intro P hP Q hQ
    rcases eq_or_ne P Q with h | h
    · exact ⟨P, hP, le_rfl, h ▸ le_rfl⟩
    · rcases hc hP hQ h with h1 | h1
      · exact ⟨Q, hQ, h1, le_rfl⟩
      · exact ⟨P, hP, le_rfl, h1⟩
  have hdir : Directed (· ≤ ·) (fun P : c => P.1.L) := by
    intro P Q
    obtain ⟨R, hR, hPR, hQR⟩ := two P.1 P.2 Q.1 Q.2
    exact ⟨⟨R, hR⟩, hPR.1, hQR.1⟩
  have adjoinMembership_4 : ∀ a, a ∈ (⨆ P : c, P.1.L) ↔ ∃ P ∈ c, a ∈ P.L := by
    intro a
    rw [Subfield.mem_iSup_of_directed hdir]
    exact ⟨fun ⟨P, h⟩ => ⟨P.1, P.2, h⟩, fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩⟩
  let d : κ → κ := fun a => if h : ∃ P ∈ c, a ∈ P.L then (Classical.choose h).d a else 0
  have hd : ∀ P ∈ c, ∀ a ∈ P.L, d a = P.d a := by
    intro P hP a ha
    have h : ∃ P ∈ c, a ∈ P.L := ⟨P, hP, ha⟩
    simp only [d, dif_pos h]
    obtain ⟨hQ, fixInProof_2⟩ := Classical.choose_spec h
    obtain ⟨R, _, hPR, hQR⟩ := two P hP _ hQ
    rw [hQR.2 a fixInProof_2, hPR.2 a ha]
  refine ⟨⟨⨆ P : c, P.1.L, d⟩, ⟨?_, ?_, ?_⟩, fun P hP => iffIff_21.mpr ⟨?_, ?_⟩⟩
  · exact (hcs hy).1.trans (fun a ha => (adjoinMembership_4 a).2 ⟨y0Impl, hy, ha⟩)
  · intro a ha
    show d a = 0
    rw [hd y0Impl hy a ((hcs hy).1 ha)]
    exact (hcs hy).2.1 a ha
  · intro a ha b hb
    obtain ⟨P, hP, hAsIdealIffValuation⟩ := (adjoinMembership_4 a).1 ha
    obtain ⟨Q, hQ, hBMemRoots⟩ := (adjoinMembership_4 b).1 hb
    obtain ⟨R, hR, hPR, hQR⟩ := two P hP Q hQ
    have ha' := hPR.1 hAsIdealIffValuation
    have hb' := hQR.1 hBMemRoots
    obtain ⟨h1, h2⟩ := (hcs hR).2.2 a ha' b hb'
    show d (a + b) = d a + d b ∧ d (a * b) = a * d b + b * d a
    rw [hd R hR _ (R.L.add_mem ha' hb'), hd R hR _ (R.L.mul_mem ha' hb'), hd R hR a ha',
      hd R hR b hb']
    exact ⟨h1, h2⟩
  · exact fun a ha => (adjoinMembership_4 a).2 ⟨P, hP, ha⟩
  · intro a ha
    exact (hd P hP a ha).symm

end trivSqZeroExt_13


section trivSqZeroExt_14
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

def trivSqZeroExt_7 (F : Subfield κ) (P : SubfieldTrivSqZeroExtData κ) (hP : TrivSqZeroExtCondition F P) : P.L →+* TrivSqZeroExt κ κ where
  toFun a := TrivSqZeroExt.inl (a : κ) + TrivSqZeroExt.inr (P.d a)
  map_one' := by
    have h := hP.2.1 1 F.one_mem
    ext
    · simp
    · simp [h]
  map_mul' a b := by
    have h := (hP.2.2 a a.2 b b.2).2
    ext
    · simp
    · simp only [Subfield.coe_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        h, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero]
      ring
  map_zero' := by
    have h := hP.2.1 0 F.zero_mem
    ext
    · simp
    · simp [h]
  map_add' a b := by
    have h := (hP.2.2 a a.2 b b.2).1
    ext
    · simp
    · simp [h]

theorem aIdentity_155 (F : Subfield κ) (P : SubfieldTrivSqZeroExtData κ) (hP : TrivSqZeroExtCondition F P) (a : P.L) :
    (trivSqZeroExt_7 F P hP a).fst = a := by simp [trivSqZeroExt_7]

theorem trivSqZeroExtEq (F : Subfield κ) (P : SubfieldTrivSqZeroExtData κ) (hP : TrivSqZeroExtCondition F P) (a : P.L) :
    (trivSqZeroExt_7 F P hP a).snd = P.d a := by simp [trivSqZeroExt_7]

theorem vIdentity_68 (F : Subfield κ) (hF : ∀ a : κ, a ^ p ∈ F) (P : SubfieldTrivSqZeroExtData κ) (hP : TrivSqZeroExtCondition F P)
    (z v : κ) (hz : z ∉ P.L) : ∃ Q : SubfieldTrivSqZeroExtData κ, TrivSqZeroExtCondition F Q ∧ P ≤ Q ∧ z ∈ Q.L ∧ Q.d z = v := by
  classical
  have hp : p.Prime := Fact.out
  let φ := trivSqZeroExt_7 F P hP
  have hPowEqPolynomial_2 : z ^ p ∈ P.L := hP.1 (hF z)
  let toXInProof : P.L := ⟨z ^ p, hPowEqPolynomial_2⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C toXInProof) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
    have h1 : (b : κ) ^ p = z ^ p := by
      have h3 := congrArg (fun t : P.L => (t : κ)) hb
      simpa using h3
    have h2 : (b : κ) = z := frobenius_inj κ p h1
    exact h2 ▸ b.2
  have hmonImpl : (Polynomial.X ^ p - Polynomial.C toXInProof).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have hFilterGtMvPolynomial : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C toXInProof) = 0 := by
    first | (simp [toXInProof]; done) | (simp [toXInProof]; exact sub_self _)
  have hzi : IsIntegral P.L z := ⟨_, hmonImpl, by rwa [Polynomial.aeval_def] at hFilterGtMvPolynomial⟩
  have hminImpl : minpoly P.L z = Polynomial.X ^ p - Polynomial.C toXInProof :=
    (minpoly.eq_of_irreducible_of_monic hirr hFilterGtMvPolynomial hmonImpl).symm
  let w : TrivSqZeroExt κ κ := (z, v)
  have hw : (minpoly P.L z).eval₂ φ w = 0 := by
    rw [hminImpl, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_pow, aIdentity_155]; rfl
    · rw [TrivSqZeroExt.snd_pow, trivSqZeroExtEq]
      show (p • (z ^ p.pred • v)) = P.d (z ^ p)
      rw [hP.2.1 _ (hF z), nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let e := IntermediateField.adjoinRootEquivAdjoin P.L hzi
  let ψ : IntermediateField.adjoin P.L {z} →+* TrivSqZeroExt κ κ :=
    (AdjoinRoot.lift φ w hw).comp e.symm.toAlgHom.toRingHom
  have H : (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp (AdjoinRoot.lift φ w hw) =
      (IntermediateField.adjoin P.L {z}).val.toRingHom.comp e.toAlgHom.toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a => ?_) ?_
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.of _ a)).fst = ((e (AdjoinRoot.of _ a) : _) : κ)
      rw [AdjoinRoot.lift_of, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, aIdentity_155]
      rfl
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.root _)).fst = ((e (AdjoinRoot.root _) : _) : κ)
      rw [AdjoinRoot.lift_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
  have hfst : ∀ t : IntermediateField.adjoin P.L {z}, (ψ t).fst = t := by
    intro t
    have h4 := congrArg (fun f => f (e.symm t)) H
    simp only [RingHom.comp_apply] at h4
    show (AdjoinRoot.lift φ w hw (e.symm t)).fst = t
    refine h4.trans ?_
    show ((e (e.symm t) : _) : κ) = t
    rw [AlgEquiv.apply_symm_apply]
  have hK : ∀ a : P.L, ψ (algebraMap P.L (IntermediateField.adjoin P.L {z}) a) = φ a := by
    intro a
    show AdjoinRoot.lift φ w hw (e.symm (algebraMap P.L _ a)) = φ a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hgen : ψ (IntermediateField.AdjoinSimple.gen P.L z) = w := by
    show AdjoinRoot.lift φ w hw (e.symm (IntermediateField.AdjoinSimple.gen P.L z)) = w
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let E := IntermediateField.adjoin P.L {z}
  have isAlgebraicInProof_149 : ∀ a ∈ P.L, a ∈ E := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : P.L)
  let matrixLog_2 : κ → κ := fun a => if h : a ∈ E then (ψ ⟨a, h⟩).snd else 0
  have hMvPolynomialIdentity_8 : ∀ a (h : a ∈ E), matrixLog_2 a = (ψ ⟨a, h⟩).snd := fun a h => by simp only [matrixLog_2, dif_pos h]
  have hFinrankLeFactorial : ∀ a ∈ P.L, matrixLog_2 a = P.d a := by
    intro a ha
    rw [hMvPolynomialIdentity_8 a (isAlgebraicInProof_149 a ha)]
    have h5 : (⟨a, isAlgebraicInProof_149 a ha⟩ : E) = algebraMap P.L E ⟨a, ha⟩ := Subtype.ext rfl
    rw [h5, hK, trivSqZeroExtEq]
  refine ⟨⟨E.toSubfield, matrixLog_2⟩, ⟨?_, ?_, ?_⟩,
    iffIff_21.mpr ⟨fun a ha => isAlgebraicInProof_149 a ha, fun a ha => (hFinrankLeFactorial a ha).symm⟩,
    IntermediateField.mem_adjoin_simple_self P.L z, ?_⟩
  · exact fun a ha => isAlgebraicInProof_149 a (hP.1 ha)
  · intro a ha
    show matrixLog_2 a = 0
    rw [hFinrankLeFactorial a (hP.1 ha)]
    exact hP.2.1 a ha
  · intro a ha b hb
    show matrixLog_2 (a + b) = matrixLog_2 a + matrixLog_2 b ∧ matrixLog_2 (a * b) = a * matrixLog_2 b + b * matrixLog_2 a
    have ha' : a ∈ E := ha
    have hb' : b ∈ E := hb
    rw [hMvPolynomialIdentity_8 a ha', hMvPolynomialIdentity_8 b hb', hMvPolynomialIdentity_8 _ (E.add_mem ha' hb'), hMvPolynomialIdentity_8 _ (E.mul_mem ha' hb')]
    have e1 : (⟨a + b, E.add_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    have e2 : (⟨a * b, E.mul_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e1, e2, map_add, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, hfst, hfst,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact ⟨rfl, by ring⟩
  · show matrixLog_2 z = v
    rw [hMvPolynomialIdentity_8 z (IntermediateField.mem_adjoin_simple_self P.L z)]
    have h6Impl : (⟨z, IntermediateField.mem_adjoin_simple_self P.L z⟩ : E) =
        IntermediateField.AdjoinSimple.gen P.L z := rfl
    rw [h6Impl, hgen]
    rfl

end trivSqZeroExt_14


section trivSqZeroExt_17
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem oneIdentity_446 (x : κ) (hx : x ∉ (frobenius κ p).fieldRange) :
    ∃ E : Derivation ℤ κ κ, E x = 1 := by
  classical
  have hF : ∀ a : κ, a ^ p ∈ (frobenius κ p).fieldRange := fun a => RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  let P0 : SubfieldTrivSqZeroExtData κ := ⟨(frobenius κ p).fieldRange, fun _ => 0⟩
  have hP0 : TrivSqZeroExtCondition (frobenius κ p).fieldRange P0 :=
    ⟨le_rfl, fun _ _ => rfl, fun a _ b _ => ⟨by simp [P0], by simp [P0]⟩⟩
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, -, hVIdentity_4, hdx⟩ := vIdentity_68 (p := p) _ hF P0 hP0 x 1 hx
  obtain ⟨m, isMaximalInProof_12, hmax⟩ := zorn_le_nonempty₀ {P : SubfieldTrivSqZeroExtData κ | TrivSqZeroExtCondition (frobenius κ p).fieldRange P}
    (fun c hcs hc y hy => ubBound _ c hcs hc y hy) LatticeSubmoduleCondition hAevalGtElim
  have hm : TrivSqZeroExtCondition (frobenius κ p).fieldRange m := hmax.1
  have htop : ∀ a, a ∈ m.L := by
    intro a
    by_contra ha
    obtain ⟨Q, hQ, hMLeIntermediateField, fixInProof_2, -⟩ := vIdentity_68 (p := p) _ hF m hm a 0 ha
    exact ha ((iffIff_21.mp (hmax.2 hQ hMLeIntermediateField)).1 fixInProof_2)
  let f : κ →+ κ := AddMonoidHom.mk' m.d (fun a b => (hm.2.2 a (htop a) b (htop b)).1)
  refine ⟨Derivation.mk' f.toIntLinearMap (fun a b => ?_), ?_⟩
  · show m.d (a * b) = a • m.d b + b • m.d a
    rw [(hm.2.2 a (htop a) b (htop b)).2, smul_eq_mul, smul_eq_mul]
  · show m.d x = 1
    rw [← (iffIff_21.mp isMaximalInProof_12).2 x hVIdentity_4, hdx]

theorem xEqPow_2 (x : κ) (h : ∀ E : Derivation ℤ κ κ, E x = 0) : ∃ x', x = x' ^ p := by
  by_cases hx : x ∈ (frobenius κ p).fieldRange
  · obtain ⟨x', hx'⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨x', hx'.symm⟩
  · obtain ⟨E, hE⟩ := oneIdentity_446 (p := p) x hx
    rw [h E] at hE
    exact absurd hE zero_ne_one

theorem sumIdentity_643 {ι : Type} (s : Finset ι) (g : ι → Derivation ℤ κ κ) (a : κ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  have h1 : (∑ i ∈ s, g i) a = ((∑ i ∈ s, g i : Derivation ℤ κ κ) : κ →ₗ[ℤ] κ) a := rfl
  rw [h1, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem xEqPow_10 {r : ℕ} (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (hallImpl : ∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) (x : κ) (hx : ∀ i, D i x = 0) :
    ∃ x', x = x' ^ p := by
  refine xEqPow_2 x fun E => ?_
  have hδ := hallImpl (E - ∑ b, E (y b) • D b) fun c => by
    rw [Derivation.sub_apply, sumIdentity_643]
    simp [Derivation.smul_apply, matrixOfApplyEq_4 y D hD]
  have h7 : (E - ∑ b, E (y b) • D b) x = 0 := by rw [hδ]; rfl
  rw [Derivation.sub_apply, sumIdentity_643] at h7
  simpa [Derivation.smul_apply, hx] using h7

theorem prodGt_13 : PrimeCharPCondition_38 := by
  intro κ _ p _ _ r y D hD
  exact ⟨prodGt_61 y D hD, fun hallImpl x hx => xEqPow_10 y D hD hallImpl x hx⟩

end trivSqZeroExt_17

end PureShimura.IntegralExpansions
