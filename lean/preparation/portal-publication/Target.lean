import Mathlib

-- CRIM (note.tex, Section 1): a position is a partition, encoded as a list of
-- positive parts in nonincreasing order. A move deletes one row (a part) or one
-- column of the Young diagram and joins the remaining pieces.

-- Deletion of column `j` (1-indexed) of the Young diagram: every row of length
-- at least `j` loses one cell; rows that become empty are discarded.
def crimColDel (l : List ℕ) (j : ℕ) : List ℕ :=
  (l.map fun x => if j ≤ x then x - 1 else x).filter (fun x => x ≠ 0)

-- All followers: delete row `i` (for each row), or delete column `j`
-- for each column `1 ≤ j ≤ λ₁` (here `λ₁ = l.foldr max 0`).
def crimFollowers (l : List ℕ) : List (List ℕ) :=
  ((List.range l.length).map fun i => l.eraseIdx i) ++
  ((List.range' 1 (l.foldr max 0)).map fun j => crimColDel l j)

-- Normal-play losing positions, by recursion with a fuel bound. Every move
-- removes at least one cell, so fuel `l.sum` (the number of cells) suffices
-- and the value does not depend on the fuel once it is at least `l.sum`.
def crimLosingAux : ℕ → List ℕ → Prop
  | 0, _ => True
  | n + 1, l => ∀ m ∈ crimFollowers l, ¬ crimLosingAux n m

-- `l ∈ 𝒫` (the player to move loses).
def crimLosing (l : List ℕ) : Prop := crimLosingAux l.sum l

-- Theorem 1 (Mehat (2026), Theorem 4), reproved in note.tex.
def wishpool_target_prop : Prop :=
  ∀ a b c d : ℕ, 1 ≤ d → d ≤ c → c ≤ b → b ≤ a →
    (crimLosing [a, b, c, d] ↔
      Even a ∧
        ((2 ≤ d ∧ ¬ (Odd b ∧ Odd c)) ∨
         (d = 1 ∧ c = 1 ∧ (b = 1 ∨ Even b)) ∨
         (d = 1 ∧ c = 2 ∧ (3 ≤ b ∨ a = 2)) ∨
         (d = 1 ∧ 3 ≤ c ∧ Odd b)))
