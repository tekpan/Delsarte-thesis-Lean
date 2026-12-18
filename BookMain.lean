import VersoManual
import DelsarteBook
open Verso.Genre Manual

/-- A browsable, multi-page textbook with a single-page companion. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .immediately
  htmlDepth := 2

def main := manualMain (%doc DelsarteBook) (config := config)
