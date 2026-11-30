import VersoSlides
import LeanPiSlides

open VersoSlides

def slidesExtraCss : CssFile where
  filename := "leanpi-slides.css"
  contents := ⟨"
.reveal {
  font-size: 28px;
}
.reveal h1 {
  font-size: 1.55em;
  margin-bottom: 0.45em;
}
.reveal ul {
  line-height: 1.38;
}
.reveal li {
  margin-bottom: 0.25em;
}
.reveal table {
  font-size: 0.62em;
  line-height: 1.32;
  width: 100%;
}
.reveal table th,
.reveal table td {
  vertical-align: top;
  text-align: left;
}
"⟩

public def main : IO UInt32 :=
  slidesMain
    (config := {
      theme := "white"
      slideNumber := true
      transition := "fade"
      width := 1160
      height := 720
      extraCss := #[slidesExtraCss]
      outputDir := "_out/slides"
    })
    (doc := %doc LeanPiSlides)
