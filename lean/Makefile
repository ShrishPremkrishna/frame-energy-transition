# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard FrameTransition/*.lean FrameEnergy/*.lean)
d = $(patsubst %,$(OUT)/FrameEnergy/%.olean,$(1))
t = $(patsubst %,$(OUT)/FrameTransition/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call d,Rows Rank): $(call d,Statement)
$(call d,Bound): $(call d,Rows Rank)
$(call d,Main): $(call d,Bound)
$(call t,Statement): $(call d,Statement)
$(call t,Projection): $(call t,Simplex)
$(call t,Bound): $(call t,Statement Projection)
$(call t,Main): $(call t,Bound) $(call d,Main)
$(call t,ProjectionStatement): $(call t,Statement)
$(call t,ProjectionTheorem): $(call t,Bound ProjectionStatement)
$(call t,Audit): $(call t,Main ProjectionTheorem)
.PHONY: all
