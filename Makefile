PYTHON ?= python3
export TZ := UTC
export SOURCE_DATE_EPOCH := 1797922734
export FORCE_SOURCE_DATE := 1
export PYTHONDONTWRITEBYTECODE := 1
.PHONY: check reproduce clean
check:
	mkdir -p build
	cp -a paper/. build/
	cd build && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
	cmp build/main.pdf longest-period-canard-author.pdf
	sha256sum -c SHA256SUMS
reproduce:
	mkdir -p build
	cp -a paper/. build/
	cd build && $(PYTHON) checks/algebra.py
	cd build && $(PYTHON) checks/conventions.py
	cd build && $(PYTHON) figures/paths.py
clean:
	rm -rf build
