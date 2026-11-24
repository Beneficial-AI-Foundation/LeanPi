/-!
Backport of `String.fromUTF8Lossy`, which Lean core gained in 4.36.

This copies `Init/Data/String/Lossy.lean` from Lean 4.36 (Apache-2.0, Lean FRO), so decoding
behaves the same on 4.35. Delete this module when moving to Lean 4.36 or later, where the core
definition would clash with it.
-/

namespace String

/-- Index of the first byte at or after `i` that is not a UTF-8 continuation byte. -/
def skipContinuationBytes (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if b[i] &&& 0xc0 == 0x80 then
      skipContinuationBytes b (i + 1)
    else i
  else i

theorem le_skipContinuationBytes (b : ByteArray) (i : Nat) :
    i ≤ skipContinuationBytes b i := by
  fun_induction skipContinuationBytes with omega

/--
Decodes a sequence of characters from their UTF-8 representation, replacing invalid byte
sequences with `�` (`U+FFFD`, the Unicode replacement character). Whenever decoding fails at some
byte, that byte and all immediately following continuation bytes are replaced by a single `�`.
-/
@[inline]
def fromUTF8Lossy (b : ByteArray) : String :=
  go 0 ""
where
  go (i : Nat) (acc : String) : String :=
    if i < b.size then
      match b.utf8DecodeChar? i with
      | some c =>
        have := c.utf8Size_pos
        go (i + c.utf8Size) (acc.push c)
      | none =>
        have := le_skipContinuationBytes b (i + 1)
        go (skipContinuationBytes b (i + 1)) (acc.push '�')
    else acc

end String
