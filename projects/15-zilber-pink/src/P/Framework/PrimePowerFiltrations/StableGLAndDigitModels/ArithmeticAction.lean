module

public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

open Finsupp

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem sizeEqQ (hq : 2 ≤ q) (l : ℕ) : CoordinateAlphabet.size (coordIndex q l) = q := by
  simp [coordIndex, CoordinateAlphabet.size]; omega

theorem iffBoth {l l' : ℕ} : coordIndex q l = coordIndex q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem coordIff (hq : 2 ≤ q) {l : ℕ} {ω ω' : MixedSampleSpace} :
    coordVar q l ω = coordVar q l ω' ↔ ω (coordIndex q l) = ω' (coordIndex q l) := by
  have h (ω : MixedSampleSpace) : (ω (coordIndex q l) : ℕ) < q := (ω (coordIndex q l)).isLt.trans_eq (sizeEqQ hq l)
  simp only [coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : MixedSampleSpace) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => coordVar q (ι l) ω

theorem singleEqCoord (ω : MixedSampleSpace) (l : ℕ) : ev q ι ω (single l 1) = coordVar q (ι l) ω := by simp [ev]

theorem evalIdentity_5 {ω ω' : MixedSampleSpace} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (coordIndex q (ι l)) = ω' (coordIndex q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [coordVar, h l hl]

open Classical in
def matrixEqAeval_2 (ω : MixedSampleSpace) (x : ℕ → ZMod q) : MixedSampleSpace := fun n =>
  if h : ∃ l, coordIndex q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem diteEqRightNotExistsEq (ω : MixedSampleSpace) (x : ℕ → ZMod q) {n : MixedAlphabetIndex} (h : ∀ l, coordIndex q (ι l) ≠ n) :
    matrixEqAeval_2 ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem coordIdentity_21 (hq : 2 ≤ q) (ω : MixedSampleSpace) (x : ℕ → ZMod q) (l : ℕ) :
    coordVar q (ι l) (matrixEqAeval_2 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', coordIndex q (ι l') = coordIndex q (ι l) := ⟨l, rfl⟩
  simp only [coordVar, matrixEqAeval_2, dite_eq_left e, ι.injective (iffBoth.1 e.choose_spec), Fin.val_ofNat,
    sizeEqQ hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem coordIffNotExistsEq (hq : 2 ≤ q) {ω ω' : MixedSampleSpace} (h : ∀ l, coordVar q (ι l) ω = coordVar q (ι l) ω')
    (h' : ∀ n, (∀ l, coordIndex q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, coordIndex q (ι l) = n
  exacts [e.choose_spec ▸ (coordIff hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) : MixedSampleSpace :=
  matrixEqAeval_2 ι ω fun l => ev q ι ω (f (single l 1))

theorem evalIdentity_57 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, coordIdentity_21 ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem pullIdentity_16 (hq : 2 ≤ q) (ω : MixedSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  coordIffNotExistsEq ι hq (fun l => by rw [← singleEqCoord, evalIdentity_57 ι hq, Module.End.one_apply, singleEqCoord])
    fun n hn => diteEqRightNotExistsEq ι ω _ hn

theorem pullIdentity_18 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  coordIffNotExistsEq ι hq (fun l => by simp only [← singleEqCoord, evalIdentity_57 ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, diteEqRightNotExistsEq ι _ _ hn]

def arithmeticActionImpl (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm MixedSampleSpace where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← pullIdentity_18 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pullIdentity_16 ι hq ω
      right_inv ω := by
        rw [← pullIdentity_18 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pullIdentity_16 ι hq ω }
  map_one' := Equiv.ext (pullIdentity_16 ι hq)
  map_mul' g h := Equiv.ext (pullIdentity_18 ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem arithmeticActionIdentity_71 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : MixedSampleSpace)
    (a : ℕ →₀ ZMod q) : ev q ι ((arithmeticActionImpl ι hq g).symm ω) a = ev q ι ω (g a) := evalIdentity_57 ι hq _ ω a

theorem arithmeticActionIdentity_67 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : MixedSampleSpace) {n : MixedAlphabetIndex}
    (h : ∀ l, coordIndex q (ι l) ≠ n) : (arithmeticActionImpl ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from diteEqRightNotExistsEq ι ω _ h

theorem renamingGt_2 (hq : 2 ≤ q) {π : Equiv.Perm MixedSampleSpace} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (formsImpl : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, coordIndex q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (signIdentity : ∀ l ∉ T, g (single l 1) = single l 1)
    (isOpenMemTarget : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => coordIndex q (ι l)) := by
  classical
  set I := T.image fun l => coordIndex q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, coordIndex q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (coordIff hq).1 ?_
      rw [← singleEqCoord, ← singleEqCoord, formsImpl, signIdentity l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [ArithmeticProofFramework.coordinatePartition, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let detEqUniv : MixedSampleSpace := fun n => if n ∈ I then π ω' n else π ω n
  have hJInvIdentity_2 : π.symm detEqUniv = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (coordIff hq).1 ?_
      rw [← singleEqCoord, formsImpl, evalIdentity_5 (ω' := π ω') ι fun k hk => ?_, ← formsImpl, singleEqCoord,
        Equiv.symm_apply_apply]
      · unfold coordVar; rw [h _ hn]
      · have hIccEqMemIcc : coordIndex q (ι k) ∈ I := Finset.mem_image_of_mem _ (isOpenMemTarget l hl hk)
        simp only [detEqUniv, hIccEqMemIcc, ↓reduceIte]
    · rw [hoff detEqUniv n hn]; simpa [detEqUniv, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [detEqUniv, hm] using
    (congrFun (show detEqUniv = π ω by rw [← hJInvIdentity_2, Equiv.apply_symm_apply]) m).symm

end ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
